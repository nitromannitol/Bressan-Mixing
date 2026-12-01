import Superexponential.Ambrosio.ActionAngle
import Superexponential.Ambrosio.TurnPhase

/-!
# Uniqueness of the regular Lagrangian flow of the turn field (Ambrosio's Theorem 6.4 for it)

Let `X` be a regular Lagrangian flow of the field `u` of a valid turn. For almost every `x`, the
trajectory `γ = X(·, x)` is Lipschitz, solves `γ' = u(γ)` at almost every time, and spends zero
time on the diagonals of the centered coordinates and on the lines where they jump (a null set
`N`; this uses the compression bound of the flow, `IsRegularLagrangianFlow.ae_avoid_null`).

* The action `R(p) = dist (project p) c` (the torus max-distance to the center, which is
  `max |y₀| |y₁|` in centered coordinates) is Lipschitz, and off `N` its derivative kills `u`
  (on a triangle `R = |y₀|` and `u = (0, ·)`, or `R = |y₁|` and `u = (·, 0)`). So `R` is constant
  along `γ` (`action_const`).
* Outside the square `u = 0` along `γ`, so `γ` is constant, and the turn fixes `x`.
* Inside the square the phase `E` of the centered coordinates is differentiable along `γ` with
  `DE(u) = (iπσ/2) E` (the exact case of C-w3's `phase_speed`), so `E(γ 1) = exp(iπσ/2) E(x)`
  (`angle_advance`), which is the phase of the quarter turn of `x`; the action and the phase
  determine the point (`norm_sub_le`), so `γ(1)` is the quarter turn of `x`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio.Turn

/-! ## Centered coordinates -/

/-- The centered coordinates of a point of the plane: the representative in `[-1/2, 1/2)²` of
`p - c̃`. -/
def ctr (a₁ a₂ ℓ : ℝ) (p : Plane) : Plane := rep (p - liftCenter a₁ a₂ ℓ)

theorem turnField_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) (p : Plane) :
    turnField a₁ a₂ ℓ ccw (project p) = squareField (sgn ccw) ℓ (ctr a₁ a₂ ℓ p) := by
  have := turnField_project a₁ a₂ ℓ ccw (p - liftCenter a₁ a₂ ℓ)
  rwa [add_sub_cancel] at this

theorem dist_eq_sup (a₁ a₂ ℓ : ℝ) (p : Plane) :
    dist (project p) (turnCenter a₁ a₂ ℓ) = sup (ctr a₁ a₂ ℓ p) := by
  have := dist_center a₁ a₂ ℓ (p - liftCenter a₁ a₂ ℓ)
  rwa [add_sub_cancel] at this

theorem ctr_apply (a₁ a₂ ℓ : ℝ) (p : Plane) (i : Fin 2) :
    ctr a₁ a₂ ℓ p i = (p i - liftCenter a₁ a₂ ℓ i) - round (p i - liftCenter a₁ a₂ ℓ i) := by
  simp [ctr, rep_apply]

theorem norm_vec (a b : ℝ) : ‖vec a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [vec, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem norm_squareField_le {σ ℓ : ℝ} (hσ : |σ| = 1) (hℓ : 0 ≤ ℓ) (y : Plane) :
    ‖squareField σ ℓ y‖ ≤ ℓ := by
  unfold squareField
  split_ifs with h1 h2
  · rw [norm_vec, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, hσ, one_mul,
      abs_mul, abs_two]
    have := le_max_left |y 0| |y 1|
    linarith
  · rw [norm_vec, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul, hσ, one_mul,
      abs_neg, abs_mul, abs_two]
    have := le_max_right |y 0| |y 1|
    linarith
  · simpa using hℓ

/-- Near a point whose centered coordinates are not on the jump lines, the centered coordinates
are a translation. -/
theorem ctr_eventuallyEq (a₁ a₂ ℓ : ℝ) {p : Plane} (h : ∀ i, ctr a₁ a₂ ℓ p i ≠ -(1 / 2)) :
    ctr a₁ a₂ ℓ =ᶠ[𝓝 p]
      fun q => q - liftCenter a₁ a₂ ℓ - lattice (nearest (p - liftCenter a₁ a₂ ℓ)) := by
  set c := liftCenter a₁ a₂ ℓ
  have hU : ∀ i : Fin 2, {q : Plane | (q - c) i ∈ Ioo ((round ((p - c) i) : ℝ) - 1 / 2)
      ((round ((p - c) i) : ℝ) + 1 / 2)} ∈ 𝓝 p := by
    intro i
    refine (isOpen_Ioo.preimage ?_).mem_nhds ?_
    · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _ |>.comp
        (continuous_id.sub continuous_const)) |>.congr fun q => rfl
    · have hmem := rep_mem_Ico (p - c) i
      have hne := h i
      simp only [ctr, rep_apply] at hmem hne
      constructor
      · rcases lt_or_eq_of_le hmem.1 with h' | h'
        · linarith
        · exact absurd h'.symm hne
      · linarith [hmem.2]
  filter_upwards [hU 0, hU 1] with q hq0 hq1
  have hn : nearest (q - c) = nearest (p - c) := by
    funext i
    simp only [nearest]
    fin_cases i
    · exact round_eq_iff.mpr ⟨hq0.1.le, hq0.2⟩
    · exact round_eq_iff.mpr ⟨hq1.1.le, hq1.2⟩
  change q - c - lattice (nearest (q - c)) = q - c - lattice (nearest (p - c))
  rw [hn]

/-! ## The null set -/

/-- A level set of a nonzero linear form on the plane has area zero. -/
theorem volume_level_zero (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) (b : ℝ) :
    volume {p : Plane | L p = b} = 0 := by
  by_cases hb : ∃ p₀, L p₀ = b
  · obtain ⟨p₀, hp₀⟩ := hb
    have hk : LinearMap.ker (L : Plane →ₗ[ℝ] ℝ) ≠ ⊤ := by
      intro h
      apply hL
      ext x
      have hx : x ∈ LinearMap.ker (L : Plane →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
      simpa using hx
    have heq : {p : Plane | L p = b} =
        (fun p => p + (-p₀)) ⁻¹' (LinearMap.ker (L : Plane →ₗ[ℝ] ℝ) : Set Plane) := by
      ext p
      simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, map_add, map_neg, hp₀]
      constructor
      · intro hp; rw [hp, add_neg_cancel]
      · intro hp; linarith
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ hk
  · push Not at hb
    have : {p : Plane | L p = b} = ∅ := by ext p; simp [hb p]
    rw [this, measure_empty]

/-- A set covered, cell by cell, by finitely many level sets of nonzero linear forms is null. -/
theorem volume_null_of_levels {S : Set Plane}
    (F : (Fin 2 → ℤ) → List ((Plane →L[ℝ] ℝ) × ℝ)) (hF : ∀ k, ∀ Lb ∈ F k, Lb.1 ≠ 0)
    (hS : ∀ p ∈ S, ∃ k, ∃ Lb ∈ F k, Lb.1 p = Lb.2) : volume S = 0 := by
  refine measure_mono_null (t := ⋃ k, ⋃ Lb ∈ {x | x ∈ F k}, {p : Plane | Lb.1 p = Lb.2}) ?_ ?_
  · intro p hp
    obtain ⟨k, Lb, hLb, h⟩ := hS p hp
    exact mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨Lb, hLb, h⟩⟩
  · refine measure_iUnion_null fun k => ?_
    refine (measure_biUnion_null_iff (List.finite_toSet (F k)).countable).2 fun Lb hLb => ?_
    exact volume_level_zero Lb.1 (hF k Lb hLb) Lb.2

/-- The coordinate forms of the plane. -/
def coord (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coord_apply (i : Fin 2) (p : Plane) : coord i p = p i := rfl

theorem coord_ne_zero (i : Fin 2) : coord i ≠ 0 := by
  intro h
  have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h
  simp [coord] at this

theorem coord_add_ne_zero : coord 0 + coord 1 ≠ 0 := by
  intro h
  have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
  simp [coord] at this

theorem coord_sub_ne_zero : coord 0 - coord 1 ≠ 0 := by
  intro h
  have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
  simp [coord] at this

theorem ctr_apply' (a₁ a₂ ℓ : ℝ) (p : Plane) (i : Fin 2) :
    ctr a₁ a₂ ℓ p i = p i - (liftCenter a₁ a₂ ℓ i + nearest (p - liftCenter a₁ a₂ ℓ) i) := by
  rw [ctr_apply]; simp [nearest]; ring

/-- The diagonals of the centered coordinates and the lines where they jump. -/
def diagSet (a₁ a₂ ℓ : ℝ) : Set Plane :=
  {p | |ctr a₁ a₂ ℓ p 0| = |ctr a₁ a₂ ℓ p 1|} ∪ {p | ∃ i, ctr a₁ a₂ ℓ p i = -(1 / 2)}

theorem volume_diagSet (a₁ a₂ ℓ : ℝ) : volume (diagSet a₁ a₂ ℓ) = 0 := by
  set c := liftCenter a₁ a₂ ℓ
  refine volume_null_of_levels (fun k =>
    [(coord 0 - coord 1, (c 0 + k 0) - (c 1 + k 1)), (coord 0 + coord 1, (c 0 + k 0) + (c 1 + k 1)),
     (coord 0, c 0 + k 0 - 1 / 2), (coord 1, c 1 + k 1 - 1 / 2)]) ?_ ?_
  · intro k Lb hLb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLb
    rcases hLb with rfl | rfl | rfl | rfl
    exacts [coord_sub_ne_zero, coord_add_ne_zero, coord_ne_zero 0, coord_ne_zero 1]
  · intro p hp
    refine ⟨nearest (p - c), ?_⟩
    have h0 := ctr_apply' a₁ a₂ ℓ p 0
    have h1 := ctr_apply' a₁ a₂ ℓ p 1
    rcases hp with hp | ⟨i, hi⟩
    · simp only [mem_setOf_eq] at hp
      rcases abs_eq_abs.mp hp with h | h
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [FunLike.coe_sub, Pi.sub_apply, coord_apply]; linarith
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        simp only [FunLike.coe_add, Pi.add_apply, coord_apply]; linarith
    · fin_cases i
      · refine ⟨(coord 0, c 0 + nearest (p - c) 0 - 1 / 2), by simp, ?_⟩
        simp only [coord_apply]; simp at hi; linarith
      · refine ⟨(coord 1, c 1 + nearest (p - c) 1 - 1 / 2), by simp, ?_⟩
        simp only [coord_apply]; simp at hi; linarith

/-- The boundary of the square, in centered coordinates. -/
def boundarySet (a₁ a₂ ℓ : ℝ) : Set Plane := {p | sup (ctr a₁ a₂ ℓ p) = ℓ / 2}

theorem volume_boundarySet (a₁ a₂ ℓ : ℝ) : volume (boundarySet a₁ a₂ ℓ) = 0 := by
  set c := liftCenter a₁ a₂ ℓ
  refine volume_null_of_levels (fun k =>
    [(coord 0, c 0 + k 0 + ℓ / 2), (coord 0, c 0 + k 0 - ℓ / 2),
     (coord 1, c 1 + k 1 + ℓ / 2), (coord 1, c 1 + k 1 - ℓ / 2)]) ?_ ?_
  · intro k Lb hLb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLb
    rcases hLb with rfl | rfl | rfl | rfl
    exacts [coord_ne_zero 0, coord_ne_zero 0, coord_ne_zero 1, coord_ne_zero 1]
  · intro p hp
    refine ⟨nearest (p - c), ?_⟩
    have h0 := ctr_apply' a₁ a₂ ℓ p 0
    have h1 := ctr_apply' a₁ a₂ ℓ p 1
    simp only [boundarySet, mem_setOf_eq, sup] at hp
    rcases max_choice |ctr a₁ a₂ ℓ p 0| |ctr a₁ a₂ ℓ p 1| with h | h <;> rw [h] at hp
    · have hl : (0 : ℝ) ≤ ℓ / 2 := by linarith [abs_nonneg (ctr a₁ a₂ ℓ p 0)]
      rcases (abs_eq hl).mp hp with h' | h'
      · exact ⟨(coord 0, c 0 + nearest (p - c) 0 + ℓ / 2), by simp,
          by simp only [coord_apply]; linarith⟩
      · exact ⟨(coord 0, c 0 + nearest (p - c) 0 - ℓ / 2), by simp,
          by simp only [coord_apply]; linarith⟩
    · have hl : (0 : ℝ) ≤ ℓ / 2 := by linarith [abs_nonneg (ctr a₁ a₂ ℓ p 1)]
      rcases (abs_eq hl).mp hp with h' | h'
      · exact ⟨(coord 1, c 1 + nearest (p - c) 1 + ℓ / 2), by simp,
          by simp only [coord_apply]; linarith⟩
      · exact ⟨(coord 1, c 1 + nearest (p - c) 1 - ℓ / 2), by simp,
          by simp only [coord_apply]; linarith⟩

end Superexponential.Ambrosio.Turn
