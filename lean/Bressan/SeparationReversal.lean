import Bressan.PlaneODE
import Bressan.SpeedFlows

/-! # The time reversal of a flow on the torus

Section 3, Step 3 of the paper on Conjecture 2 uses the lift to the plane of the time reversal
`u(t,z) = -v(1-t,z)` of the field `v` of Theorem 2. Its flow `Φ` exists because `u` is smooth and
periodic. By uniqueness of solution curves, `Φ_1` inverts the time-one map of `v`, so it projects
to the inverse `F = G⁻¹` of the map `G` of the torus, and it is continuous. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Bressan.Separation
open Bressan.Repair Bressan.Speed

/-- The time reversal of the velocity of a flow. -/
def reversed (X : IncompressibleFlow) (t : ℝ) (p : Plane) : Plane := -X.velocity (1 - t) p

theorem reversed_smooth (X : IncompressibleFlow) :
    ContDiff ℝ ∞ (Function.uncurry (reversed X)) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => X.velocity (1 - q.1) q.2) :=
    X.smoothVelocity.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  exact h.neg

theorem reversed_periodic (X : IncompressibleFlow) (t : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    reversed X t (p + lattice k) = reversed X t p := by
  simp [reversed, X.periodic]

/-- The flow of the time reversal exists, its time-one map is continuous, and it projects to the
inverse of the map of the torus induced by the original flow. -/
theorem reversal (R : Realized) : ∃ Φ : ℝ → Plane → Plane,
    IsFlow (reversed R.flow) Φ ∧ Continuous (Φ 1) ∧
      ∀ p, project (Φ 1 p) = R.map.symm (project p) := by
  have hu := boundedLipschitz_of_periodic (reversed_smooth R.flow) (reversed_periodic R.flow)
  have hv := boundedLipschitz_of_periodic R.flow.smoothVelocity R.flow.periodic
  obtain ⟨Φ, hΦ⟩ := flow_exists hu
  refine ⟨Φ, hΦ, flow_continuous hu hΦ 1 ⟨zero_le_one, le_rfl⟩, fun p => ?_⟩
  -- The forward trajectory from `Φ₁ p` and the backward run of `Φ` from `p` solve the same
  -- equation from the same point.
  have forward : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => R.flow.trajectory s (Φ 1 p))
      (R.flow.velocity t (R.flow.trajectory t (Φ 1 p))) (Icc 0 1) t :=
    fun t ht => (R.flow.solves t ht (Φ 1 p)).hasDerivWithinAt
  have backward : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Φ (1 - s) p)
      (R.flow.velocity t (Φ (1 - t) p)) (Icc 0 1) t := by
    intro t ht
    have hs : 1 - t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := (hΦ.2 p (1 - t) hs).scomp t ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
      (show MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) from
        fun s hs' => ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
    refine h.congr_deriv ?_
    simp [reversed]
  have same := curve_unique hv forward backward (by simp [R.flow.initial]) 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, hΦ.1] at same
  have h := R.projects (Φ 1 p)
  rw [same] at h
  rw [h, MeasurableEquiv.symm_apply_apply]

end Bressan.Separation
