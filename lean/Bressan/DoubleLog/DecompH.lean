import Bressan.DoubleLog.Interp
import Bressan.DoubleLog.BeurlingL2
import Bressan.DoubleLog.RankTwo

/-! # The estimates of `h` in the proof of Proposition 8

On `B_{r/2}` the function `h` of Step 3 is bounded by `|T(χ Ẽ₂)|/2 + N`, where `N = |E|` is the
norm of the part of `Dv` that is not a multiple of `U`, `Ẽ₂` is the bounded combination of the
entries of `Dv` of Step 2 and `χ` is the cutoff of Lemma 7. This file bounds the three quantities
`∫_{B_{r/2}} |T(χ Ẽ₂)|` (by the `L²` isometry of `T`), `sup |T(χ Ẽ₂)|` (by Lemma 6) and
`sup_{B_{r/2}} N` (by the interpolation inequality of Lemma 6(i), after a cutoff and a Lipschitz
extension), in terms of `ν ≥ ∫_{B_{2r}} N`, `α₀ ≥ sup N` and the Lipschitz constant `L`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- A continuous function dominated by `N`, vanishing off `B_{2r}`, has `L¹` norm at most `ν`. -/
theorem integral_norm_le_of_dom {r : ℝ} {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hF : Continuous F) {N : Plane → ℝ} (hN : Continuous N) {ν : ℝ}
    (hν : ∫ x in Metric.ball (0 : Plane) (2 * r), N x ≤ ν) (hFN : ∀ x, ‖F x‖ ≤ N x)
    (hF0 : ∀ x ∉ Metric.ball (0 : Plane) (2 * r), F x = 0) : ∫ x, ‖F x‖ ≤ ν := by
  have h1 : ∫ x in Metric.ball (0 : Plane) (2 * r), ‖F x‖ = ∫ x, ‖F x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hF0 x hx])
  rw [← h1]
  refine le_trans (setIntegral_mono_on ?_ ?_ Metric.isOpen_ball.measurableSet
    (fun x _ => hFN x)) hν
  · exact hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      Metric.ball_subset_closedBall
  · exact hN.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      Metric.ball_subset_closedBall

/-- Part (3) of `h_estimates`: the sup of `N` on `B_{r/2}`, by a cutoff, a Lipschitz extension and
the interpolation inequality. -/
theorem sup_le_cutoff {r : ℝ} (hr : 0 < r) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ1 : ∀ x ∈ Metric.ball (0 : Plane) (3 / 2 * r), χ x = 1)
    (hχ0 : ∀ x ∉ Metric.ball (0 : Plane) (2 * r), χ x = 0) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r)
    {N : Plane → ℝ} (hN : Continuous N) (hN0 : ∀ x, 0 ≤ N x) {ν α₀ L : ℝ}
    (hν : ∫ x in Metric.ball (0 : Plane) (2 * r), N x ≤ ν)
    (hα₀ : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), N x ≤ α₀)
    (hNlip : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), ∀ y ∈ Metric.ball (0 : Plane) (2 * r),
      |N x - N y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) (hν0 : 0 ≤ ν) (hα0 : 0 ≤ α₀) :
    ∀ x ∈ Metric.ball (0 : Plane) (r / 2),
      N x ≤ 2 * (3 * α₀ / r + L) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by
  intro x₀ hx₀
  set B : Set Plane := Metric.ball (0 : Plane) (2 * r) with hB
  have hlipOn : LipschitzOnWith L.toNNReal N B := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
    exact hNlip x hx y hy
  obtain ⟨Ĝ, hĜ, hĜN⟩ := hlipOn.extend_real
  set Ĝ' : Plane → ℝ := fun x => max 0 (min (Ĝ x) α₀) with hĜ'
  have hĜ'lip : LipschitzWith L.toNNReal Ĝ' := (hĜ.min_const α₀).const_max 0
  have hĜ'0 : ∀ x, 0 ≤ Ĝ' x := fun x => le_max_left _ _
  have hĜ'α : ∀ x, Ĝ' x ≤ α₀ := fun x => max_le hα0 (min_le_right _ _)
  have hĜ'N : ∀ x ∈ B, Ĝ' x = N x := fun x hx => by
    simp only [hĜ', ← hĜN hx]
    rw [min_eq_left (hα₀ x hx), max_eq_right (hN0 x)]
  have hχlip : LipschitzWith (3 / r).toNNReal χ :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hχ.differentiable (by simp)) (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]; exact hχd x)
  set G : Plane → ℝ := fun x => χ x * Ĝ' x with hG
  set γ : ℝ := 3 * α₀ / r + L with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hGlip : LipschitzWith γ.toNNReal G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hχlip.dist_le_mul x y
    have h2 := hĜ'lip.dist_le_mul x y
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    rw [Real.coe_toNNReal _ hL] at h2
    rw [Real.coe_toNNReal _ hγ0]
    simp only [dist_eq_norm] at h1 h2 ⊢
    have e : G x - G y = (χ x - χ y) * Ĝ' x + χ y * (Ĝ' x - Ĝ' y) := by simp only [hG]; ring
    rw [e]
    have a1 : |(χ x - χ y) * Ĝ' x| ≤ 3 / r * ‖x - y‖ * α₀ := by
      rw [abs_mul, abs_of_nonneg (hĜ'0 x)]
      exact mul_le_mul h1 (hĜ'α x) (hĜ'0 x) (by positivity)
    have a2 : |χ y * (Ĝ' x - Ĝ' y)| ≤ L * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (hχ01 y).1]
      calc _ ≤ 1 * (L * ‖x - y‖) := mul_le_mul (hχ01 y).2 h2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 3 / r * ‖x - y‖ * α₀ + L * ‖x - y‖ := add_le_add a1 a2
      _ = γ * ‖x - y‖ := by simp only [hγ]; field_simp
  have hG0 : ∀ x ∉ B, G x = 0 := fun x hx => by simp [hG, hχ0 x hx]
  have hGc : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (2 * r))
      fun y hy => by
        by_contra h
        exact hy (hG0 y fun hh => h (Metric.ball_subset_closedBall hh))
  have hGN : ∀ x, ‖G x‖ ≤ N x := fun x => by
    by_cases hx : x ∈ B
    · rw [Real.norm_of_nonneg (mul_nonneg (hχ01 x).1 (hĜ'0 x))]
      show χ x * Ĝ' x ≤ N x
      simp only [hĜ'N x hx]
      calc _ ≤ 1 * N x := mul_le_mul_of_nonneg_right (hχ01 x).2 (hN0 x)
        _ = _ := one_mul _
    · rw [hG0 x hx, norm_zero]; exact hN0 x
  have hint := integral_norm_le_of_dom hGlip.continuous hN hν hGN hG0
  have hx2 : x₀ ∈ Metric.ball (0 : Plane) (3 / 2 * r) := by
    refine Metric.ball_subset_ball ?_ hx₀; linarith
  have hx2B : x₀ ∈ B := Metric.ball_subset_ball (by linarith) hx₀
  have hGx : G x₀ = N x₀ := by simp only [hG, hχ1 x₀ hx2, hĜ'N x₀ hx2B, one_mul]
  have key := norm_le_interp hGlip hGc x₀
  rw [Real.coe_toNNReal _ hγ0, Real.norm_of_nonneg (mul_nonneg (hχ01 x₀).1 (hĜ'0 x₀)),
    ← show G x₀ = χ x₀ * Ĝ' x₀ from rfl, hGx] at key
  have hp : 0 ≤ γ ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by positivity
  calc N x₀ ≤ 3 / 2 * γ ^ (2 / 3 : ℝ) * (∫ y, ‖G y‖) ^ (1 / 3 : ℝ) := key
    _ ≤ 3 / 2 * γ ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by
      gcongr
    _ ≤ _ := by nlinarith

theorem h_estimates {r : ℝ} (hr : 0 < r) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ1 : ∀ x ∈ Metric.ball (0 : Plane) (3 / 2 * r), χ x = 1)
    (hχ0 : ∀ x ∉ Metric.ball (0 : Plane) (2 * r), χ x = 0) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r)
    {E₂ : Plane → ℂ} (hE₂ : ContDiff ℝ ∞ E₂) {N : Plane → ℝ} (hN : Continuous N)
    (hN0 : ∀ x, 0 ≤ N x) {ν α₀ L : ℝ}
    (hν : ∫ x in Metric.ball (0 : Plane) (2 * r), N x ≤ ν)
    (hα₀ : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), N x ≤ α₀)
    (hNlip : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), ∀ y ∈ Metric.ball (0 : Plane) (2 * r),
      |N x - N y| ≤ L * ‖x - y‖)
    (hE₂N : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), ‖E₂ x‖ ≤ N x)
    (hE₂d : ∀ x ∈ Metric.ball (0 : Plane) (2 * r), ‖fderiv ℝ E₂ x‖ ≤ L) :
    (∫⁻ x in Metric.ball (0 : Plane) (r / 2),
        ‖beurling (fun y => (χ y : ℂ) * E₂ y) x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt Real.pi * (r / 2) * Real.sqrt (α₀ * ν))) ∧
    (∀ x, ‖beurling (fun y => (χ y : ℂ) * E₂ y) x‖ ≤
      10 * (3 * α₀ / r + L) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ)) ∧
    (∀ x ∈ Metric.ball (0 : Plane) (r / 2),
      N x ≤ 2 * (3 * α₀ / r + L) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ)) := by
  set B : Set Plane := Metric.ball (0 : Plane) (2 * r) with hB
  set g : Plane → ℂ := fun y => (χ y : ℂ) * E₂ y with hg
  have hL : 0 ≤ L := (norm_nonneg _).trans (hE₂d 0 (Metric.mem_ball_self (by linarith)))
  have h0B : (0 : Plane) ∈ B := Metric.mem_ball_self (by linarith)
  have hα0 : 0 ≤ α₀ := (hN0 0).trans (hα₀ 0 h0B)
  have hNint : IntegrableOn N B :=
    hN.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      Metric.ball_subset_closedBall
  have hν0 : 0 ≤ ν := (setIntegral_nonneg Metric.isOpen_ball.measurableSet
    (fun x _ => hN0 x)).trans hν
  have hχc : ContDiff ℝ ∞ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hgs : ContDiff ℝ ∞ g := hχc.mul hE₂
  have hg0 : ∀ x ∉ B, g x = 0 := fun x hx => by simp [hg, hχ0 x hx]
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (2 * r))
      fun y hy => by
        by_contra h
        exact hy (hg0 y fun hh => h (Metric.ball_subset_closedBall hh))
  have hgN : ∀ x, ‖g x‖ ≤ N x := fun x => by
    by_cases hx : x ∈ B
    · rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 x).1]
      calc _ ≤ 1 * N x := mul_le_mul (hχ01 x).2 (hE₂N x hx) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [hg0 x hx, norm_zero]; exact hN0 x
  have hint := integral_norm_le_of_dom hgs.continuous hN hν hgN hg0
  refine ⟨?_, ?_, sup_le_cutoff hr hχ hχ01 hχ1 hχ0 hχd hN hN0 hν hα₀ hNlip hL hν0 hα0⟩
  · -- (1)
    refine (lintegral_ball_norm_beurling_le (hgs.of_le (by norm_cast)) hgc 0 (by positivity)).trans ?_
    have h2 : ∫⁻ z, ‖g z‖ₑ ^ 2 ≤ ENNReal.ofReal (α₀ * ν) := by
      calc ∫⁻ z, ‖g z‖ₑ ^ 2
          ≤ ∫⁻ z, B.indicator (fun z => ENNReal.ofReal α₀ * ENNReal.ofReal (N z)) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ B
            · rw [Set.indicator_of_mem hz, ← ofReal_norm, sq, ← ENNReal.ofReal_mul (norm_nonneg _),
                ← ENNReal.ofReal_mul hα0]
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul ((hgN z).trans (hα₀ z hz)) (hgN z) (norm_nonneg _) hα0
            · simp [hg0 z hz]
        _ = ENNReal.ofReal α₀ * ∫⁻ z in B, ENNReal.ofReal (N z) := by
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
              lintegral_const_mul _ hN.measurable.ennreal_ofReal]
        _ = ENNReal.ofReal α₀ * ENNReal.ofReal (∫ z in B, N z) := by
            rw [ofReal_integral_eq_lintegral_ofReal hNint (Eventually.of_forall hN0)]
        _ ≤ ENNReal.ofReal α₀ * ENNReal.ofReal ν := by gcongr
        _ = _ := (ENNReal.ofReal_mul hα0).symm
    calc ENNReal.ofReal (Real.sqrt Real.pi * (r / 2)) * (∫⁻ z, ‖g z‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (Real.sqrt Real.pi * (r / 2)) * (ENNReal.ofReal (α₀ * ν)) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← Real.sqrt_eq_rpow, mul_assoc]
  · -- (2)
    intro x
    have hder : ∀ y, ‖fderiv ℝ g y‖ ≤ ‖χ y‖ * ‖fderiv ℝ E₂ y‖ + ‖E₂ y‖ * ‖fderiv ℝ χ y‖ := by
      intro y
      have h1 : HasFDerivAt (fun y => (χ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χ y)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y
          ((hχ.differentiable (by simp)) y).hasFDerivAt
      have h2 : HasFDerivAt E₂ (fderiv ℝ E₂ y) y :=
        ((hE₂.differentiable (by simp)) y).hasFDerivAt
      have h3 : fderiv ℝ g y = (χ y : ℂ) • fderiv ℝ E₂ y +
          E₂ y • Complex.ofRealCLM.comp (fderiv ℝ χ y) := (h1.mul h2).fderiv
      rw [h3]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Complex.norm_real]
      · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simpa using (fderiv ℝ χ y).le_opNorm v
    have hγ : ∀ y, ‖fderiv ℝ g y‖ ≤ 3 * α₀ / r + L := by
      intro y
      refine (hder y).trans ?_
      by_cases hy : y ∈ B
      · have a : ‖χ y‖ * ‖fderiv ℝ E₂ y‖ ≤ L := by
          rw [Real.norm_of_nonneg (hχ01 y).1]
          calc _ ≤ 1 * L := mul_le_mul (hχ01 y).2 (hE₂d y hy) (norm_nonneg _) zero_le_one
            _ = L := one_mul _
        have b : ‖E₂ y‖ * ‖fderiv ℝ χ y‖ ≤ 3 * α₀ / r := by
          calc _ ≤ α₀ * (3 / r) :=
                mul_le_mul ((hE₂N y hy).trans (hα₀ y hy)) (hχd y) (norm_nonneg _) hα0
            _ = _ := by ring
        linarith
      · rw [hχ0 y hy, fderiv_cutoff_eq_zero_outer hr hχ hχ0 hy]
        simp only [norm_zero, mul_zero, zero_mul, add_zero]
        positivity
    have h1 := norm_beurling_le (hgs.of_le (by norm_cast)) hgc hγ x
    refine h1.trans ?_
    have hγ0 : 0 ≤ 3 * α₀ / r + L := by positivity
    gcongr

end Bressan.DoubleLog
