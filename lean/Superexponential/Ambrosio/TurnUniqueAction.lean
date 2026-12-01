import Superexponential.Ambrosio.TurnUnique

/-!
# The action is differentiable off the diagonals and its derivative kills the field of the turn

For the turn `(a₁, a₂, ℓ, ccw)` let `act p = sup (ctr p)`, the torus distance from `project p` to the
center of the square. It is `1`-Lipschitz (`lipschitzWith_act`), and at a point off `diagSet` it is
differentiable with a derivative that is a multiple of a coordinate form `p ↦ p i`, namely the one
in which `ctr p` is largest, while the field has that coordinate equal to zero
(`exists_act_deriv`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio.Turn

variable (a₁ a₂ ℓ : ℝ)

/-- The action `R(p) = sup (ctr p)`. -/
def act (p : Plane) : ℝ := sup (ctr a₁ a₂ ℓ p)

theorem act_eq (p : Plane) : act a₁ a₂ ℓ p = dist (project p) (turnCenter a₁ a₂ ℓ) :=
  (dist_eq_sup a₁ a₂ ℓ p).symm

theorem lipschitzWith_act : LipschitzWith 1 (act a₁ a₂ ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [act_eq, act_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  calc |dist (project p) (turnCenter a₁ a₂ ℓ) - dist (project q) (turnCenter a₁ a₂ ℓ)|
      ≤ dist (project p) (project q) := abs_dist_sub_le _ _ _
    _ ≤ sup (p - q) := dist_project_le_sup p q
    _ ≤ ‖p - q‖ := max_le (abs_apply_le_norm _ 0) (abs_apply_le_norm _ 1)
    _ = dist p q := (dist_eq_norm _ _).symm

variable {a₁ a₂ ℓ}

theorem squareField_apply_zero {σ : ℝ} {y : Plane} (h : |y 1| < |y 0|) :
    squareField σ ℓ y 0 = 0 := by
  unfold squareField
  split_ifs <;> simp [vec]

theorem squareField_apply_one {σ : ℝ} {y : Plane} (h : |y 0| < |y 1|) :
    squareField σ ℓ y 1 = 0 := by
  have : ¬ |y 1| < |y 0| := not_lt.2 h.le
  unfold squareField
  split_ifs <;> simp [vec]

/-- Near a point off the jump lines where `|ctr 1| < |ctr 0|`, the action is `|q 0 - a|`. -/
theorem hasFDerivAt_act_zero {p : Plane} (hk : ∀ i, ctr a₁ a₂ ℓ p i ≠ -(1 / 2))
    (hlt : |ctr a₁ a₂ ℓ p 1| < |ctr a₁ a₂ ℓ p 0|) :
    ∃ s : ℝ, HasFDerivAt (act a₁ a₂ ℓ) (s • coord 0) p := by
  set c := liftCenter a₁ a₂ ℓ
  set n := nearest (p - c)
  let τ : Plane → Plane := fun q => q - c - lattice n
  have hτ0 : ∀ q, τ q 0 = q 0 - (c 0 + n 0) := fun q => by simp [τ, lattice]; ring
  have hτ1 : ∀ q, τ q 1 = q 1 - (c 1 + n 1) := fun q => by simp [τ, lattice]; ring
  have heq := ctr_eventuallyEq a₁ a₂ ℓ hk
  have hcp : ∀ i, ctr a₁ a₂ ℓ p i = τ p i := fun i => by
    have := heq.self_of_nhds
    rw [this]
  have hcont : ContinuousAt (fun q => |τ q 0| - |τ q 1|) p := by
    have h0 : Continuous fun q : Plane => τ q 0 := by
      simp only [hτ0]; exact ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous).sub continuous_const
    have h1 : Continuous fun q : Plane => τ q 1 := by
      simp only [hτ1]; exact ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous).sub continuous_const
    exact (continuous_abs.comp h0 |>.sub (continuous_abs.comp h1)).continuousAt
  have hpos : 0 < |τ p 0| - |τ p 1| := by rw [← hcp, ← hcp]; linarith
  have hev : ∀ᶠ q in 𝓝 p, 0 < |τ q 0| - |τ q 1| := hcont.eventually (lt_mem_nhds hpos)
  have hne : τ p 0 ≠ 0 := by
    intro h
    have := abs_nonneg (τ p 1)
    rw [h, abs_zero] at hpos
    linarith
  have hd : HasFDerivAt (fun q : Plane => |τ q 0|)
      ((SignType.sign (τ p 0) : ℝ) • coord 0) p := by
    have hin : HasFDerivAt (fun q : Plane => τ q 0) (coord 0) p := by
      simp only [hτ0]
      exact (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt.sub_const _
    exact (hasDerivAt_abs hne).comp_hasFDerivAt p hin
  refine ⟨_, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [heq, hev] with q hq hq'
  show sup (ctr a₁ a₂ ℓ q) = |τ q 0|
  rw [hq]
  exact sup_eq_left (by linarith)

/-- Near a point off the jump lines where `|ctr 0| < |ctr 1|`, the action is `|q 1 - b|`. -/
theorem hasFDerivAt_act_one {p : Plane} (hk : ∀ i, ctr a₁ a₂ ℓ p i ≠ -(1 / 2))
    (hlt : |ctr a₁ a₂ ℓ p 0| < |ctr a₁ a₂ ℓ p 1|) :
    ∃ s : ℝ, HasFDerivAt (act a₁ a₂ ℓ) (s • coord 1) p := by
  set c := liftCenter a₁ a₂ ℓ
  set n := nearest (p - c)
  let τ : Plane → Plane := fun q => q - c - lattice n
  have hτ0 : ∀ q, τ q 0 = q 0 - (c 0 + n 0) := fun q => by simp [τ, lattice]; ring
  have hτ1 : ∀ q, τ q 1 = q 1 - (c 1 + n 1) := fun q => by simp [τ, lattice]; ring
  have heq := ctr_eventuallyEq a₁ a₂ ℓ hk
  have hcp : ∀ i, ctr a₁ a₂ ℓ p i = τ p i := fun i => by
    have := heq.self_of_nhds
    rw [this]
  have hcont : ContinuousAt (fun q => |τ q 1| - |τ q 0|) p := by
    have h0 : Continuous fun q : Plane => τ q 0 := by
      simp only [hτ0]; exact ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous).sub continuous_const
    have h1 : Continuous fun q : Plane => τ q 1 := by
      simp only [hτ1]; exact ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous).sub continuous_const
    exact (continuous_abs.comp h1 |>.sub (continuous_abs.comp h0)).continuousAt
  have hpos : 0 < |τ p 1| - |τ p 0| := by rw [← hcp, ← hcp]; linarith
  have hev : ∀ᶠ q in 𝓝 p, 0 < |τ q 1| - |τ q 0| := hcont.eventually (lt_mem_nhds hpos)
  have hne : τ p 1 ≠ 0 := by
    intro h
    have := abs_nonneg (τ p 0)
    rw [h, abs_zero] at hpos
    linarith
  have hd : HasFDerivAt (fun q : Plane => |τ q 1|)
      ((SignType.sign (τ p 1) : ℝ) • coord 1) p := by
    have hin : HasFDerivAt (fun q : Plane => τ q 1) (coord 1) p := by
      simp only [hτ1]
      exact (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt.sub_const _
    exact (hasDerivAt_abs hne).comp_hasFDerivAt p hin
  refine ⟨_, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [heq, hev] with q hq hq'
  show sup (ctr a₁ a₂ ℓ q) = |τ q 1|
  rw [hq]
  exact sup_eq_right (by linarith)

/-- Off `diagSet` the action is differentiable and its derivative kills the field of the turn. -/
theorem exists_act_deriv (ccw : Bool) {p : Plane} (hp : p ∉ diagSet a₁ a₂ ℓ) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (act a₁ a₂ ℓ) L p ∧
      L (turnField a₁ a₂ ℓ ccw (project p)) = 0 := by
  simp only [diagSet, mem_union, mem_setOf_eq, not_or, not_exists] at hp
  obtain ⟨hne, hk⟩ := hp
  rw [turnField_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨s, hs⟩ := hasFDerivAt_act_one (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) hk h
    refine ⟨_, hs, ?_⟩
    simp [coord_apply, squareField_apply_one h]
  · obtain ⟨s, hs⟩ := hasFDerivAt_act_zero (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) hk h
    refine ⟨_, hs, ?_⟩
    simp [coord_apply, squareField_apply_zero h]

end Superexponential.Ambrosio.Turn
