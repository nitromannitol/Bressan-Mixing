import Superexponential.Ambrosio.SmoothFlowBoot
import Superexponential.Ambrosio.Statements

/-!
# Smooth dependence of the flow of a smooth periodic field on the plane

`smoothFlows : SmoothFlows`. A smooth `ℤ²`-periodic field on the plane is bounded and Lipschitz,
hence has a global flow (`Superexponential.Ambrosio.ODE.exists_isGlobalFlow`), and the flow is
smooth in time and space together (`contDiff_uncurry_of_bounded`).
-/

noncomputable section

open Set
open scoped NNReal ContDiff

namespace Superexponential.Ambrosio

open ODE

/-- A smooth `ℤ²`-periodic field on the plane is bounded and Lipschitz. -/
theorem bounded_lipschitz_of_periodic {w : Plane → Plane} (hw : ContDiff ℝ ∞ w)
    (hper : ∀ p k, w (p + lattice k) = w p) :
    (∃ M : ℝ, ∀ p, ‖w p‖ ≤ M) ∧ ∃ K : ℝ≥0, LipschitzWith K w := by
  -- every point is a lattice translate of a point of the ball of radius two
  have hcov : ∀ p : Plane, ∃ k : Fin 2 → ℤ, p + lattice k ∈ Metric.closedBall (0 : Plane) 2 := by
    intro p
    refine ⟨fun i => -⌊p i⌋, ?_⟩
    have hk : ∀ i, (p + lattice fun i => -⌊p i⌋) i = Int.fract (p i) := fun i => by
      simp [lattice, ← Int.self_sub_floor, sub_eq_add_neg]
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, hk, hk]
    have h0 := Int.fract_nonneg (p 0)
    have h1 := Int.fract_nonneg (p 1)
    have h0' := Int.fract_lt_one (p 0)
    have h1' := Int.fract_lt_one (p 1)
    rw [abs_of_nonneg h0, abs_of_nonneg h1]
    calc √(Int.fract (p 0) ^ 2 + Int.fract (p 1) ^ 2) ≤ √(2 ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hS : IsCompact (Metric.closedBall (0 : Plane) 2) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  have hshift : ∀ (p : Plane) (k : Fin 2 → ℤ), fderiv ℝ w (p + lattice k) = fderiv ℝ w p := by
    intro p k
    have : w = fun x => w (x + lattice k) := funext fun x => (hper x k).symm
    conv_rhs => rw [this]
    exact (fderiv_comp_add_right _).symm
  refine ⟨⟨max M 0, fun p => ?_⟩, ⟨C.toNNReal, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hcov p
    rw [← hper p k]
    exact (hM _ hk).trans (le_max_left _ _)
  · refine lipschitzWith_of_nnnorm_fderiv_le (hw.differentiable (by simp)) fun p => ?_
    obtain ⟨k, hk⟩ := hcov p
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    rw [← hshift p k]
    exact (hC _ hk).trans (le_max_left _ _)

/-- **Smooth dependence on initial data** (`SmoothFlows`): a smooth `ℤ²`-periodic field on the
plane has a flow, defined for all times, that is smooth in time and space together. -/
theorem smoothFlows : SmoothFlows := by
  intro w hw hper
  obtain ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ := bounded_lipschitz_of_periodic hw hper
  obtain ⟨Φ, hΦ⟩ := exists_isGlobalFlow hM hK
  exact ⟨Φ, contDiff_uncurry_of_bounded hw hM hΦ, hΦ.1, hΦ.2⟩

end Superexponential.Ambrosio
