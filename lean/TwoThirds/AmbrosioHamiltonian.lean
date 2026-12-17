import Superexponential.Ambrosio.TurnHamiltonian

/-!
# Part B for a general Lipschitz Hamiltonian

Superexponential's `TurnHamiltonian.lean` proves, for the Hamiltonian `hamiltonian a₁ a₂ ℓ` of a
turn, that the mollified flow nearly conserves it. The proof uses only that `H` is Lipschitz and
that the field is `J ∇H` almost everywhere (`J (a, b) = (-b, a)`). This file is that proof with `H`
as a parameter, for the half turn and the slides:

* `AmbrosioHam_Hδ δ H = H ⋆ ρ_δ` is smooth (`AmbrosioHam_Hδ_contDiff`), with
  `DH_δ(x) v = ∫ ρ_δ(x - z) ∂_v H(z) dz` (`AmbrosioHam_fderiv_Hδ_eq`, integration by parts against
  the Lipschitz `H`), and `|H_δ - H| ≤ K δ` (`AmbrosioHam_Hδ_close`);
* the mollified field is `J ∇H_δ` (`AmbrosioHam_mollify_eq`);
* `AmbrosioHam_conserved`: along every flow of the mollified field, `|H(φ t x) - H x| ≤ 2 K δ`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped Convolution ContDiff NNReal

namespace TwoThirds

open Superexponential (Plane)
open Superexponential.Ambrosio (mollify IsFlow)
open Superexponential.Ambrosio.Mollify

/-- The mollified Hamiltonian `H ⋆ ρ_δ`. -/
def AmbrosioHam_Hδ (δ : ℝ) (H : Plane → ℝ) : Plane → ℝ :=
  H ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (rho δ)

variable {H : Plane → ℝ} {K : ℝ≥0}

theorem AmbrosioHam_Hδ_contDiff (δ : ℝ) (hH : LipschitzWith K H) :
    ContDiff ℝ ∞ (AmbrosioHam_Hδ δ H) :=
  (rho_compact δ).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hH.continuous.locallyIntegrable (μ := volume) (rho_contDiff δ)

theorem AmbrosioHam_fderiv_Hδ (δ : ℝ) (hH : LipschitzWith K H) (x v : Plane) :
    fderiv ℝ (AmbrosioHam_Hδ δ H) x v = ∫ z, H z * fderiv ℝ (rho δ) (x - z) v := by
  have hd := (rho_compact δ).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hH.continuous.locallyIntegrable (μ := volume) (rho_contDiff δ |>.of_le (by simp)) x
  have hex := ((rho_compact δ).fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR Plane) (hH.continuous.locallyIntegrable (μ := volume))
    ((rho_contDiff δ).continuous_fderiv (by simp)) x
  have hd' : HasFDerivAt (AmbrosioHam_Hδ δ H) _ x := hd
  rw [hd'.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp

theorem AmbrosioHam_fderiv_Hδ_eq (δ : ℝ) (hH : LipschitzWith K H) (x v : Plane) :
    fderiv ℝ (AmbrosioHam_Hδ δ H) x v = ∫ z, rho δ (x - z) * lineDeriv ℝ H z v := by
  rw [AmbrosioHam_fderiv_Hδ δ hH]
  set g : Plane → ℝ := fun z => rho δ (x - z) with hg
  have hgc : HasCompactSupport g := (rho_compact δ).comp_homeomorph (Homeomorph.subLeft x)
  have hgs : ContDiff ℝ ∞ g := (rho_contDiff δ).comp (contDiff_const.sub contDiff_id)
  obtain ⟨D, hD⟩ := hgs.lipschitzWith_of_hasCompactSupport hgc (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hH hD hgc v
  have hl : ∀ z, lineDeriv ℝ g z (-v) = fderiv ℝ (rho δ) (x - z) v := by
    intro z
    have h1 : HasFDerivAt g (-(fderiv ℝ (rho δ) (x - z))) z := by
      have := ((rho_contDiff δ).differentiable (by simp) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_sub x)
      have e : (fderiv ℝ (rho δ) (x - z)).comp (-(ContinuousLinearMap.id ℝ Plane)) =
          -(fderiv ℝ (rho δ) (x - z)) := by ext w; simp
      rw [e] at this
      exact this
    rw [h1.hasLineDerivAt (-v) |>.lineDeriv]
    simp
  simp only [hl] at key
  have e1 : (∫ z, H z * fderiv ℝ (rho δ) (x - z) v) =
      ∫ z, fderiv ℝ (rho δ) (x - z) v * H z := by simp_rw [mul_comm]
  rw [e1, ← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [hg, mul_comm]

theorem AmbrosioHam_Hδ_apply (δ : ℝ) (y : Plane) :
    AmbrosioHam_Hδ δ H y = ∫ s, rho δ s * H (y - s) := by
  unfold AmbrosioHam_Hδ
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have := integral_sub_left_eq_self (fun z => H z * rho δ (y - z)) volume y
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp [mul_comm]

/-- `|H_δ - H| ≤ K δ`. -/
theorem AmbrosioHam_Hδ_close {δ : ℝ} (hδ : 0 < δ) (hH : LipschitzWith K H) (y : Plane) :
    |AmbrosioHam_Hδ δ H y - H y| ≤ K * δ := by
  have hint : Integrable (fun s => rho δ s * H (y - s)) := by
    have hc : Continuous fun s => rho δ s * H (y - s) :=
      (rho_continuous δ).mul (hH.continuous.comp (continuous_const.sub continuous_id))
    refine hc.integrable_of_hasCompactSupport ?_
    exact (rho_compact δ).mul_right
  have e : AmbrosioHam_Hδ δ H y - H y = ∫ s, rho δ s * (H (y - s) - H y) := by
    simp_rw [mul_sub]
    rw [integral_sub hint ((rho_integrable δ).mul_const _), AmbrosioHam_Hδ_apply,
      integral_mul_const, rho_integral, one_mul]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun s => rho δ s * (K * δ))
    ((rho_integrable δ).mul_const _) (Eventually.of_forall fun s => ?_)).trans ?_
  · by_cases hs : rho δ s = 0
    · simp [hs]
    · have hs' : s ∈ Function.support (rho δ) := hs
      rw [ContDiffBump.support_normed_eq, Superexponential.Ambrosio.bump_rOut hδ,
        Metric.mem_ball, dist_zero_right] at hs'
      rw [norm_mul, Real.norm_of_nonneg (rho_nonneg δ s)]
      refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg δ s)
      have := hH.dist_le_mul (y - s) y
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left hs'.le K.coe_nonneg)
  · rw [integral_mul_const, rho_integral, one_mul]

/-- The mollified field is `J ∇H_δ`, if the field is `J ∇H` almost everywhere. -/
theorem AmbrosioHam_mollify_eq (δ : ℝ) (hH : LipschitzWith K H) {u : Plane → Plane}
    (hm : Measurable u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B)
    (hae : ∀ᵐ z, u z 0 = -lineDeriv ℝ H z (EuclideanSpace.single 1 1) ∧
      u z 1 = lineDeriv ℝ H z (EuclideanSpace.single 0 1)) (x : Plane) :
    mollify δ u x 0 = -fderiv ℝ (AmbrosioHam_Hδ δ H) x (EuclideanSpace.single 1 1) ∧
      mollify δ u x 1 = fderiv ℝ (AmbrosioHam_Hδ δ H) x (EuclideanSpace.single 0 1) := by
  rw [Superexponential.Ambrosio.Turn.Ham.mollify_apply δ hm hB,
    Superexponential.Ambrosio.Turn.Ham.mollify_apply δ hm hB, AmbrosioHam_fderiv_Hδ_eq δ hH,
    AmbrosioHam_fderiv_Hδ_eq δ hH]
  constructor
  · rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz.1]; ring
  · refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz.2]

/-- **Part B.** Along every flow of the mollified field, `H` is conserved up to `2 K δ`. -/
theorem AmbrosioHam_conserved {δ : ℝ} (hδ : 0 < δ) (hH : LipschitzWith K H) {u : Plane → Plane}
    (hm : Measurable u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B)
    (hae : ∀ᵐ z, u z 0 = -lineDeriv ℝ H z (EuclideanSpace.single 1 1) ∧
      u z 1 = lineDeriv ℝ H z (EuclideanSpace.single 0 1))
    {φ : ℝ → Plane → Plane} (hφ : IsFlow (mollify δ u) φ) (x : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1, |H (φ t x) - H x| ≤ 2 * K * δ := by
  intro t ht
  obtain ⟨hinit, hd⟩ := hφ
  set w := mollify δ u with hw
  set Hd := AmbrosioHam_Hδ δ H with hHd
  have hdiff : Differentiable ℝ Hd := (AmbrosioHam_Hδ_contDiff δ hH).differentiable (by simp)
  have hw0 : ∀ y, fderiv ℝ Hd y (w y) = 0 := by
    intro y
    rw [clm_apply_eq_sum, Fin.sum_univ_two, (AmbrosioHam_mollify_eq δ hH hm hB hae y).1,
      (AmbrosioHam_mollify_eq δ hH hm hB hae y).2]
    ring
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => Hd (φ s x)) 0 (Icc 0 1) s := by
    intro s hs
    have := (hdiff (φ s x)).hasFDerivAt.comp_hasDerivWithinAt s (hd x s hs)
    rw [hw0] at this
    exact this
  have hconst := constant_of_derivWithin_zero (f := fun s => Hd (φ s x)) (a := 0) (b := 1)
    (fun s hs => (hf s hs).differentiableWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))) t ht
  simp only [hinit] at hconst
  have c1 := AmbrosioHam_Hδ_close hδ hH (φ t x)
  have c2 := AmbrosioHam_Hδ_close hδ hH x
  rw [← hHd] at c1 c2
  calc |H (φ t x) - H x| = |(H (φ t x) - Hd (φ t x)) + (Hd x - H x)| := by
        rw [hconst]; ring_nf
    _ ≤ K * δ + K * δ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ c2)
        rwa [abs_sub_comm]
    _ = 2 * K * δ := by ring

end TwoThirds
