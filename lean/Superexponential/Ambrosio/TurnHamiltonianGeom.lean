import Superexponential.Ambrosio.TurnCoords
import Superexponential.Ambrosio.MollifyBasic

/-!
# The Hamiltonian of the turn: geometry (part B, first half)

In the centered coordinates `Y p = rep (p - c̃)`, the Hamiltonian is `H = hH ∘ Y` with
`hH y = min (sup y) (ℓ/2) ^ 2`, and the field of the turn is `squareField σ ℓ ∘ Y`. We show that
`H` is periodic and `ℓ`-Lipschitz, and that `u = σ J ∇H` almost everywhere, where `∇H` is the
(line-derivative) gradient and `J (a, b) = (-b, a)`.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace Superexponential.Ambrosio.Turn.Ham

/-- The centered representative `Y p = rep (p - c̃)` in `[-1/2, 1/2)²`. -/
def Y (a₁ a₂ ℓ : ℝ) (p : Plane) : Plane := rep (p - liftCenter a₁ a₂ ℓ)

/-- The Hamiltonian in centered coordinates. -/
def hH (ℓ : ℝ) (y : Plane) : ℝ := min (sup y) (ℓ / 2) ^ 2

theorem rep_add_lattice (p : Plane) (k : Fin 2 → ℤ) : rep (p + lattice k) = rep p := by
  ext i
  rw [rep_apply, rep_apply]
  have : round (p i + (k i : ℝ)) = round (p i) + k i := round_add_intCast _ _
  simp only [PiLp.add_apply, lattice, this]
  push_cast
  ring

theorem hamiltonian_eq (a₁ a₂ ℓ : ℝ) (p : Plane) :
    hamiltonian a₁ a₂ ℓ p = hH ℓ (Y a₁ a₂ ℓ p) := by
  have : project p = project (liftCenter a₁ a₂ ℓ + (p - liftCenter a₁ a₂ ℓ)) := by
    rw [add_sub_cancel]
  simp only [hamiltonian, hH, Y]
  rw [this, dist_center]

theorem turnField_eq_Y (a₁ a₂ ℓ : ℝ) (ccw : Bool) (p : Plane) :
    turnField a₁ a₂ ℓ ccw (project p) = squareField (sgn ccw) ℓ (Y a₁ a₂ ℓ p) := by
  have : project p = project (liftCenter a₁ a₂ ℓ + (p - liftCenter a₁ a₂ ℓ)) := by
    rw [add_sub_cancel]
  rw [this, turnField_project]
  rfl

theorem Y_add (a₁ a₂ ℓ : ℝ) (p h : Plane) (hh : sup (Y a₁ a₂ ℓ p + h) < 1 / 2) :
    Y a₁ a₂ ℓ (p + h) = Y a₁ a₂ ℓ p + h := by
  have e : p + h - liftCenter a₁ a₂ ℓ =
      (Y a₁ a₂ ℓ p + h) + lattice (nearest (p - liftCenter a₁ a₂ ℓ)) := by
    simp only [Y, rep]; abel
  have hh' : sup (Y a₁ a₂ ℓ p + h) < 1 / 2 := hh
  have : Y a₁ a₂ ℓ (p + h) = rep (p + h - liftCenter a₁ a₂ ℓ) := rfl
  rw [this, e, rep_add_lattice, rep_eq_self hh']

/-! ## `H` is periodic and Lipschitz -/

theorem hamiltonian_periodic (a₁ a₂ ℓ : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    hamiltonian a₁ a₂ ℓ (p + lattice k) = hamiltonian a₁ a₂ ℓ p := by
  simp only [hamiltonian, project_add_lattice]

theorem hamiltonian_lipschitz (a₁ a₂ ℓ : ℝ) (h₀ : 0 < ℓ) :
    LipschitzWith (Real.toNNReal ℓ) (hamiltonian a₁ a₂ ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ h₀.le, dist_eq_norm]
  set c := turnCenter a₁ a₂ ℓ
  set s := dist (project p) c
  set s' := dist (project q) c
  have hs : 0 ≤ s := dist_nonneg
  have hs' : 0 ≤ s' := dist_nonneg
  have hd : |s - s'| ≤ ‖p - q‖ := by
    refine (abs_dist_sub_le _ _ _).trans ?_
    exact (dist_project_le_sup p q).trans
      (max_le (abs_apply_le_norm _ 0) (abs_apply_le_norm _ 1))
  have h1 : min s (ℓ / 2) ≤ ℓ / 2 := min_le_right _ _
  have h2 : min s' (ℓ / 2) ≤ ℓ / 2 := min_le_right _ _
  have h3 : 0 ≤ min s (ℓ / 2) := le_min hs (by linarith)
  have h4 : 0 ≤ min s' (ℓ / 2) := le_min hs' (by linarith)
  have h5 : |min s (ℓ / 2) - min s' (ℓ / 2)| ≤ |s - s'| := abs_min_sub_min_le_max _ _ _ _ |>.trans
    (by simp)
  simp only [hamiltonian]
  calc |min s (ℓ / 2) ^ 2 - min s' (ℓ / 2) ^ 2|
      = |min s (ℓ / 2) - min s' (ℓ / 2)| * (min s (ℓ / 2) + min s' (ℓ / 2)) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg h3 h4), mul_comm]
    _ ≤ ‖p - q‖ * ℓ := by
        apply mul_le_mul (h5.trans hd) (by linarith) (add_nonneg h3 h4) (norm_nonneg _)
    _ = ℓ * ‖p - q‖ := mul_comm _ _

/-! ## The gradient of `H` -/

theorem dist_eq_sup_Y (a₁ a₂ ℓ : ℝ) (p : Plane) :
    dist (project p) (turnCenter a₁ a₂ ℓ) = sup (Y a₁ a₂ ℓ p) := by
  have : project p = project (liftCenter a₁ a₂ ℓ + (p - liftCenter a₁ a₂ ℓ)) := by
    rw [add_sub_cancel]
  rw [this, dist_center]; rfl

variable {a₁ a₂ ℓ : ℝ}

/-- Far from the square, `H` is locally constant. -/
theorem lineDeriv_far {p : Plane} (hp : ℓ / 2 < sup (Y a₁ a₂ ℓ p)) (v : Plane) :
    lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) p v = 0 := by
  have hc : Continuous fun t : ℝ => dist (project (p + t • v)) (turnCenter a₁ a₂ ℓ) :=
    (Mollify.project_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).dist
      continuous_const
  have h0 : ℓ / 2 < dist (project (p + (0 : ℝ) • v)) (turnCenter a₁ a₂ ℓ) := by
    simpa [dist_eq_sup_Y] using hp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ / 2 < dist (project (p + t • v)) (turnCenter a₁ a₂ ℓ) :=
    (hc.tendsto 0).eventually (lt_mem_nhds h0)
  have : (fun t : ℝ => hamiltonian a₁ a₂ ℓ (p + t • v)) =ᶠ[𝓝 0] fun _ => (ℓ / 2) ^ 2 := by
    filter_upwards [hev] with t ht
    simp only [hamiltonian, min_eq_right ht.le]
  unfold lineDeriv
  rw [this.deriv_eq]; simp

theorem near_eventually {p v : Plane} (hp : sup (Y a₁ a₂ ℓ p) < ℓ / 2) (hℓ : ℓ ≤ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Y a₁ a₂ ℓ (p + t • v) = Y a₁ a₂ ℓ p + t • v := by
  have hc : Continuous fun t : ℝ => sup (Y a₁ a₂ ℓ p + t • v) := by
    unfold sup; fun_prop
  have h0 : sup (Y a₁ a₂ ℓ p + (0 : ℝ) • v) < 1 / 2 := by simp; linarith
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with t ht
  exact Y_add a₁ a₂ ℓ p _ ht

theorem lineDeriv_A {p : Plane} (hℓ : ℓ ≤ 1) (hp : sup (Y a₁ a₂ ℓ p) < ℓ / 2)
    (hA : |Y a₁ a₂ ℓ p 1| < |Y a₁ a₂ ℓ p 0|) (v : Plane) :
    lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) p v = 2 * Y a₁ a₂ ℓ p 0 * v 0 := by
  set y := Y a₁ a₂ ℓ p with hy
  have hsup : sup y = |y 0| := by
    unfold sup; exact max_eq_left hA.le
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), |y 1 + t * v 1| < |y 0 + t * v 0| := by
    have h1 : Continuous fun t : ℝ => |y 1 + t * v 1| := by fun_prop
    have h2 : Continuous fun t : ℝ => |y 0 + t * v 0| := by fun_prop
    exact (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hA))
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), |y 0 + t * v 0| < ℓ / 2 := by
    have h2 : Continuous fun t : ℝ => |y 0 + t * v 0| := by fun_prop
    exact (h2.continuousAt.eventually_lt continuousAt_const (by simpa [← hsup] using hp))
  have : (fun t : ℝ => hamiltonian a₁ a₂ ℓ (p + t • v)) =ᶠ[𝓝 0]
      fun t => (y 0 + t * v 0) ^ 2 := by
    filter_upwards [near_eventually (v := v) hp hℓ, c1, c2] with t ht h1 h2
    rw [hamiltonian_eq, ht, hH]
    have e : sup (y + t • v) = |y 0 + t * v 0| := by
      unfold sup; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact max_eq_left h1.le
    rw [e, min_eq_left h2.le, sq_abs]
  have hd : HasDerivAt (fun t : ℝ => (y 0 + t * v 0) ^ 2) (2 * y 0 * v 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y 0 + t * v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_add (y 0)
    have h2 := h1.fun_pow 2
    exact h2.congr_deriv (by simp)
  unfold lineDeriv
  rw [this.deriv_eq, hd.deriv]

theorem lineDeriv_B {p : Plane} (hℓ : ℓ ≤ 1) (hp : sup (Y a₁ a₂ ℓ p) < ℓ / 2)
    (hB : |Y a₁ a₂ ℓ p 0| < |Y a₁ a₂ ℓ p 1|) (v : Plane) :
    lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) p v = 2 * Y a₁ a₂ ℓ p 1 * v 1 := by
  set y := Y a₁ a₂ ℓ p with hy
  have hsup : sup y = |y 1| := by
    unfold sup; exact max_eq_right hB.le
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), |y 0 + t * v 0| < |y 1 + t * v 1| := by
    have h1 : Continuous fun t : ℝ => |y 0 + t * v 0| := by fun_prop
    have h2 : Continuous fun t : ℝ => |y 1 + t * v 1| := by fun_prop
    exact (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hB))
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), |y 1 + t * v 1| < ℓ / 2 := by
    have h2 : Continuous fun t : ℝ => |y 1 + t * v 1| := by fun_prop
    exact (h2.continuousAt.eventually_lt continuousAt_const (by simpa [← hsup] using hp))
  have : (fun t : ℝ => hamiltonian a₁ a₂ ℓ (p + t • v)) =ᶠ[𝓝 0]
      fun t => (y 1 + t * v 1) ^ 2 := by
    filter_upwards [near_eventually (v := v) hp hℓ, c1, c2] with t ht h1 h2
    rw [hamiltonian_eq, ht, hH]
    have e : sup (y + t • v) = |y 1 + t * v 1| := by
      unfold sup; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact max_eq_right h1.le
    rw [e, min_eq_left h2.le, sq_abs]
  have hd : HasDerivAt (fun t : ℝ => (y 1 + t * v 1) ^ 2) (2 * y 1 * v 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y 1 + t * v 1) (v 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).const_add (y 1)
    have h2 := h1.fun_pow 2
    exact h2.congr_deriv (by simp)
  unfold lineDeriv
  rw [this.deriv_eq, hd.deriv]

/-! ## The exceptional set is null -/

theorem volume_hyperplane (l : Plane →L[ℝ] ℝ) (hl : l ≠ 0) (a : ℝ) :
    volume {y : Plane | l y = a} = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, l z ≠ 0 := by
    by_contra h; push Not at h; exact hl (ContinuousLinearMap.ext h)
  set y₀ : Plane := (a / l z) • z
  have hy₀ : l y₀ = a := by simp [y₀, field]
  have e : {y : Plane | l y = a} = (fun y => y + (-y₀)) ⁻¹' (LinearMap.ker (l : Plane →ₗ[ℝ] ℝ) : Set Plane) := by
    ext y; simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    simp [hy₀]
    constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun h => hz ?_
  have : z ∈ LinearMap.ker (l : Plane →ₗ[ℝ] ℝ) := by rw [h]; trivial
  simpa using this

theorem volume_exceptional (ℓ : ℝ) :
    volume {y : Plane | sup y = ℓ / 2 ∨ |y 0| = |y 1|} = 0 := by
  let l0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have n0 : l0 ≠ 0 := fun h => by
    have := congrArg (fun l : Plane →L[ℝ] ℝ => l (EuclideanSpace.single 0 1)) h
    simp [l0] at this
  have n1 : l1 ≠ 0 := fun h => by
    have := congrArg (fun l : Plane →L[ℝ] ℝ => l (EuclideanSpace.single 1 1)) h
    simp [l1] at this
  have nm : l0 - l1 ≠ 0 := fun h => by
    have := congrArg (fun l : Plane →L[ℝ] ℝ => l (EuclideanSpace.single 0 1)) h
    simp [l0, l1] at this
  have np : l0 + l1 ≠ 0 := fun h => by
    have := congrArg (fun l : Plane →L[ℝ] ℝ => l (EuclideanSpace.single 0 1)) h
    simp [l0, l1] at this
  refine measure_mono_null (t := {y | l0 y = ℓ / 2} ∪ {y | l0 y = -(ℓ / 2)} ∪ {y | l1 y = ℓ / 2} ∪
    {y | l1 y = -(ℓ / 2)} ∪ {y | (l0 - l1) y = 0} ∪ {y | (l0 + l1) y = 0}) ?_ ?_
  · intro y hy
    simp only [mem_union, mem_setOf_eq, sub_apply, add_apply, l0, l1, EuclideanSpace.coe_proj]
    rcases hy with h | h
    · have hm : |y 0| = ℓ / 2 ∨ |y 1| = ℓ / 2 := by
        unfold sup at h
        rcases max_choice |y 0| |y 1| with e | e <;> rw [e] at h <;> simp [h]
      rcases hm with hm | hm
      · rcases abs_choice (y 0) with e | e
        · left; left; left; left; left; linarith
        · left; left; left; left; right; linarith
      · rcases abs_choice (y 1) with e | e
        · left; left; left; right; linarith
        · left; left; right; linarith
    · rcases abs_choice (y 0) with e | e <;> rcases abs_choice (y 1) with e' | e'
      · left; right; linarith
      · right; linarith
      · right; linarith
      · left; right; linarith
  · refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null ?_ ?_) ?_) ?_) ?_) ?_
    all_goals first
      | exact volume_hyperplane _ n0 _
      | exact volume_hyperplane _ n1 _
      | exact volume_hyperplane _ nm _
      | exact volume_hyperplane _ np _

theorem ae_not_exceptional (a₁ a₂ ℓ : ℝ) :
    ∀ᵐ p : Plane, ¬ (sup (Y a₁ a₂ ℓ p) = ℓ / 2 ∨ |Y a₁ a₂ ℓ p 0| = |Y a₁ a₂ ℓ p 1|) := by
  rw [ae_iff]
  simp only [not_not]
  refine measure_mono_null (t := ⋃ k : Fin 2 → ℤ,
    (fun p => p + (-(liftCenter a₁ a₂ ℓ + lattice k))) ⁻¹'
      {y : Plane | sup y = ℓ / 2 ∨ |y 0| = |y 1|}) ?_ ?_
  · intro p hp
    simp only [mem_iUnion, mem_preimage, mem_setOf_eq]
    refine ⟨nearest (p - liftCenter a₁ a₂ ℓ), ?_⟩
    have : p + -(liftCenter a₁ a₂ ℓ + lattice (nearest (p - liftCenter a₁ a₂ ℓ))) =
        Y a₁ a₂ ℓ p := by
      simp only [Y, rep]; abel
    rw [this]; exact hp
  · refine measure_iUnion_null fun k => ?_
    rw [measure_preimage_add_right]
    exact volume_exceptional ℓ

/-- Almost everywhere, the field of the turn is `σ J ∇H`. -/
theorem ae_field_eq (ccw : Bool) (hℓ : ℓ ≤ 1) :
    ∀ᵐ p : Plane,
      turnField a₁ a₂ ℓ ccw (project p) 0 =
          -sgn ccw * lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) p (EuclideanSpace.single 1 1) ∧
        turnField a₁ a₂ ℓ ccw (project p) 1 =
          sgn ccw * lineDeriv ℝ (hamiltonian a₁ a₂ ℓ) p (EuclideanSpace.single 0 1) := by
  filter_upwards [ae_not_exceptional a₁ a₂ ℓ] with p hp
  push Not at hp
  obtain ⟨h1, h2⟩ := hp
  rw [turnField_eq_Y]
  set y := Y a₁ a₂ ℓ p with hy
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · -- inside the square
    have hsq : max |y 0| |y 1| < ℓ / 2 := hlt
    rcases lt_or_gt_of_ne h2 with hB | hA
    · rw [lineDeriv_B hℓ hlt hB, lineDeriv_B hℓ hlt hB]
      have : ¬ |y 1| < |y 0| := not_lt.2 hB.le
      have e : squareField (sgn ccw) ℓ y = vec (sgn ccw * (-(2 * y 1))) 0 := by
        unfold squareField; rw [if_pos hsq, if_neg this]
      rw [e]; simp [vec, hy]
    · rw [lineDeriv_A hℓ hlt hA, lineDeriv_A hℓ hlt hA]
      have e : squareField (sgn ccw) ℓ y = vec 0 (sgn ccw * (2 * y 0)) := by
        unfold squareField; rw [if_pos hsq, if_pos hA]
      rw [e]; simp [vec, hy]
  · rw [lineDeriv_far hgt, lineDeriv_far hgt]
    have : ¬ max |y 0| |y 1| < ℓ / 2 := not_lt.2 hgt.le
    simp [squareField, this]

end Superexponential.Ambrosio.Turn.Ham
