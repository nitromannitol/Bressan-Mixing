import Superexponential.Ambrosio.TurnHamiltonianGeom
import Superexponential.Ambrosio.MollifyDiv
import Superexponential.Ambrosio.Shift

/-!
# The mollified turn flow nearly conserves the Hamiltonian (part B)

With `H = hamiltonian a₁ a₂ ℓ` (Lipschitz) and `H_δ = H ⋆ ρ_δ` (smooth), the mollified field is
`σ J ∇H_δ` (differentiate the convolution in the bump, integrate by parts against the Lipschitz
function `H`, and use `u = σ J ∇H` almost everywhere, `TurnHamiltonianGeom`). So `H_δ` is constant
along any flow of the mollified field, and `|H_δ - H| ≤ ℓ δ`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped Convolution ContDiff

namespace Superexponential.Ambrosio.Turn.Ham
open Superexponential.Ambrosio.Mollify

def Hδ (δ a₁ a₂ ℓ : ℝ) : Plane → ℝ :=
  (hamiltonian a₁ a₂ ℓ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (rho δ)

variable {a₁ a₂ ℓ : ℝ}

theorem H_continuous (a₁ a₂ : ℝ) (h₀ : 0 < ℓ) : Continuous (hamiltonian a₁ a₂ ℓ) :=
  (hamiltonian_lipschitz a₁ a₂ ℓ h₀).continuous

theorem Hδ_contDiff (δ : ℝ) (h₀ : 0 < ℓ) : ContDiff ℝ ∞ (Hδ δ a₁ a₂ ℓ) :=
  (rho_compact δ).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (H_continuous a₁ a₂ h₀).locallyIntegrable (μ := volume) (rho_contDiff δ)

theorem fderiv_Hδ (δ : ℝ) (h₀ : 0 < ℓ) (x v : Plane) :
    fderiv ℝ (Hδ δ a₁ a₂ ℓ) x v = ∫ z, hamiltonian a₁ a₂ ℓ z * fderiv ℝ (rho δ) (x - z) v := by
  have hd := (rho_compact δ).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (H_continuous a₁ a₂ h₀).locallyIntegrable (μ := volume) (rho_contDiff δ |>.of_le (by simp)) x
  have hex := ((rho_compact δ).fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR Plane) ((H_continuous a₁ a₂ h₀).locallyIntegrable (μ := volume))
    ((rho_contDiff δ).continuous_fderiv (by simp)) x
  have hd' : HasFDerivAt (Hδ δ a₁ a₂ ℓ) _ x := hd
  rw [hd'.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp

theorem fderiv_Hδ_eq (δ : ℝ) (h₀ : 0 < ℓ) (x v : Plane) :
    fderiv ℝ (Hδ δ a₁ a₂ ℓ) x v =
      ∫ z, rho δ (x - z) * lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) z v := by
  rw [fderiv_Hδ δ h₀]
  set g : Plane → ℝ := fun z => rho δ (x - z) with hg
  have hgc : HasCompactSupport g := (rho_compact δ).comp_homeomorph (Homeomorph.subLeft x)
  have hgs : ContDiff ℝ ∞ g := (rho_contDiff δ).comp (contDiff_const.sub contDiff_id)
  obtain ⟨D, hD⟩ := hgs.lipschitzWith_of_hasCompactSupport hgc (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) (hamiltonian_lipschitz a₁ a₂ ℓ h₀) hD hgc v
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
  have e1 : (∫ z, hamiltonian a₁ a₂ ℓ z * fderiv ℝ (rho δ) (x - z) v) =
      ∫ z, fderiv ℝ (rho δ) (x - z) v * hamiltonian a₁ a₂ ℓ z := by simp_rw [mul_comm]
  rw [e1, ← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [hg, mul_comm]


theorem Hδ_apply (δ : ℝ) (y : Plane) :
    Hδ δ a₁ a₂ ℓ y = ∫ s, rho δ s * hamiltonian a₁ a₂ ℓ (y - s) := by
  unfold Hδ
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have := integral_sub_left_eq_self (fun z => hamiltonian a₁ a₂ ℓ z * rho δ (y - z)) volume y
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp [mul_comm]

/-- `|H_δ - H| ≤ ℓ δ`. -/
theorem Hδ_close {δ : ℝ} (hδ : 0 < δ) (h₀ : 0 < ℓ) (y : Plane) :
    |Hδ δ a₁ a₂ ℓ y - hamiltonian a₁ a₂ ℓ y| ≤ ℓ * δ := by
  have hint : Integrable (fun s => rho δ s * hamiltonian a₁ a₂ ℓ (y - s)) := by
    have hc : Continuous fun s => rho δ s * hamiltonian a₁ a₂ ℓ (y - s) :=
      (rho_continuous δ).mul ((H_continuous a₁ a₂ h₀).comp (continuous_const.sub continuous_id))
    refine hc.integrable_of_hasCompactSupport ?_
    exact (rho_compact δ).mul_right
  have e : Hδ δ a₁ a₂ ℓ y - hamiltonian a₁ a₂ ℓ y =
      ∫ s, rho δ s * (hamiltonian a₁ a₂ ℓ (y - s) - hamiltonian a₁ a₂ ℓ y) := by
    simp_rw [mul_sub]
    rw [integral_sub hint ((rho_integrable δ).mul_const _), Hδ_apply, integral_mul_const,
      rho_integral, one_mul]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun s => rho δ s * (ℓ * δ))
    ((rho_integrable δ).mul_const _) (Eventually.of_forall fun s => ?_)).trans ?_
  · by_cases hs : rho δ s = 0
    · simp [hs]
    · have hs' : s ∈ Function.support (rho δ) := hs
      rw [ContDiffBump.support_normed_eq, bump_rOut hδ, Metric.mem_ball, dist_zero_right] at hs'
      rw [norm_mul, Real.norm_of_nonneg (rho_nonneg δ s)]
      refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg δ s)
      have := (hamiltonian_lipschitz a₁ a₂ ℓ h₀).dist_le_mul (y - s) y
      rw [Real.dist_eq, Real.coe_toNNReal _ h₀.le, dist_eq_norm, sub_sub_cancel_left,
        norm_neg] at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left hs'.le h₀.le)
  · rw [integral_mul_const, rho_integral, one_mul]

/-! ## The mollified field is `σ J ∇H_δ` -/

theorem norm_turnField_le' (a₁ a₂ ℓ : ℝ) (ccw : Bool) (h₀ : 0 ≤ ℓ) (z : TwoTorus) :
    ‖turnField a₁ a₂ ℓ ccw z‖ ≤ ℓ := by
  rw [turnField_eq]
  exact norm_uField_le ℓ _ h₀ (abs_sigma ccw) _

theorem mollify_apply (δ : ℝ) {u : Plane → Plane} (hm : Measurable u) {B : ℝ}
    (hB : ∀ z, ‖u z‖ ≤ B) (x : Plane) (i : Fin 2) :
    mollify δ u x i = ∫ z, rho δ (x - z) * u z i := by
  have hint : Integrable (fun z => rho δ (x - z) • u z) := by
    refine Integrable.mono' (g := fun z => rho δ (x - z) * B)
      (((rho_integrable δ).comp_sub_left x).mul_const B) ?_ (Eventually.of_forall fun z => ?_)
    · exact (((rho_continuous δ).comp (continuous_const.sub continuous_id)).measurable.smul
        hm).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (rho_nonneg δ _)]
      exact mul_le_mul_of_nonneg_left (hB z) (rho_nonneg δ _)
  have h1 : mollify δ u x = ∫ z, rho δ (x - z) • u z := by
    unfold mollify
    have := integral_sub_left_eq_self (fun z => rho δ (x - z) • u z) volume x
    simp only [sub_sub_cancel] at this
    exact this
  have h2 := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) hint
  rw [h1]
  simpa using h2.symm

theorem mollify_turn_eq (δ : ℝ) (ccw : Bool) (h₀ : 0 < ℓ) (h₁ : ℓ ≤ 1) (x : Plane) :
    mollify δ (turnField a₁ a₂ ℓ ccw ∘ project) x 0 =
        -sgn ccw * fderiv ℝ (Hδ δ a₁ a₂ ℓ) x (EuclideanSpace.single 1 1) ∧
      mollify δ (turnField a₁ a₂ ℓ ccw ∘ project) x 1 =
        sgn ccw * fderiv ℝ (Hδ δ a₁ a₂ ℓ) x (EuclideanSpace.single 0 1) := by
  have hm : Measurable (turnField a₁ a₂ ℓ ccw ∘ project) :=
    (measurable_turnField a₁ a₂ ℓ ccw).comp measurable_project
  have hB : ∀ z, ‖(turnField a₁ a₂ ℓ ccw ∘ project) z‖ ≤ ℓ := fun z =>
    norm_turnField_le' a₁ a₂ ℓ ccw h₀.le _
  rw [mollify_apply δ hm hB, mollify_apply δ hm hB, fderiv_Hδ_eq δ h₀, fderiv_Hδ_eq δ h₀]
  have hae := ae_field_eq (a₁ := a₁) (a₂ := a₂) ccw h₁
  constructor
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp only [Function.comp_apply, hz.1]; ring
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp only [Function.comp_apply, hz.2]; ring

/-- The mollified flow nearly conserves the Hamiltonian. -/
theorem _root_.Superexponential.Ambrosio.Turn.hamiltonianConserved {a₁ a₂ ℓ : ℝ} (ccw : Bool)
    (h₀ : 0 < ℓ) (h₁ : ℓ ≤ 1) : HamiltonianConserved a₁ a₂ ℓ ccw := by
  intro δ hδ φ hφ x t ht
  obtain ⟨hinit, hd⟩ := hφ
  set w := mollify δ (turnField a₁ a₂ ℓ ccw ∘ project) with hw
  set Hd := Hδ δ a₁ a₂ ℓ with hHd
  have hdiff : Differentiable ℝ Hd := (Hδ_contDiff δ h₀).differentiable (by simp)
  have hw0 : ∀ y, fderiv ℝ Hd y (w y) = 0 := by
    intro y
    rw [clm_apply_eq_sum, Fin.sum_univ_two, (mollify_turn_eq δ ccw h₀ h₁ y).1,
      (mollify_turn_eq δ ccw h₀ h₁ y).2]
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
  have c1 := Hδ_close (a₁ := a₁) (a₂ := a₂) hδ h₀ (φ t x)
  have c2 := Hδ_close (a₁ := a₁) (a₂ := a₂) hδ h₀ x
  rw [← hHd] at c1 c2
  calc |hamiltonian a₁ a₂ ℓ (φ t x) - hamiltonian a₁ a₂ ℓ x|
      = |(hamiltonian a₁ a₂ ℓ (φ t x) - Hd (φ t x)) + (Hd x - hamiltonian a₁ a₂ ℓ x)| := by
        rw [hconst]; ring_nf
    _ ≤ ℓ * δ + ℓ * δ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ c2)
        rwa [abs_sub_comm]
    _ = 2 * ℓ * δ := by ring

end Superexponential.Ambrosio.Turn.Ham
