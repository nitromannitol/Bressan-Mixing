import Superexponential.Smoothing.RotationAngle

/-! Adapted from `lean/Bressan/RoundedFlow.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set MeasureTheory Real
open scoped Classical ContDiff
namespace Superexponential.Smoothing.Smooth
section Flow
variable {p : ℕ}

/-! ### The explicit flow -/

/-- The point with energy `E` on the ray of angle `θ`: `√(E/f(θ)) (cos θ, sin θ)`. -/
def rayPt (p : ℕ) (E θ : ℝ) : ℝ × ℝ := Real.sqrt (E / fθ p θ) • uvec θ

lemma Hp_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 ≤ E) (θ : ℝ) : Hp p (rayPt p E θ) = E := by
  have hf := fθ_pos hp θ
  rw [rayPt, Hp_smul hp, Real.sq_sqrt (div_nonneg hE hf.le)]
  change E / fθ p θ * fθ p θ = E
  field_simp

/-- Polar angle of a point of the plane (`Complex.arg`). -/
def angle (z : ℝ × ℝ) : ℝ := Complex.arg (⟨z.1, z.2⟩ : ℂ)

/-- Euclidean modulus of a point of the plane. -/
def eucl (z : ℝ × ℝ) : ℝ := ‖(⟨z.1, z.2⟩ : ℂ)‖

lemma eucl_smul_uvec_angle (z : ℝ × ℝ) : eucl z • uvec (angle z) = z := by
  ext
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨z.1, z.2⟩) = z.1
    rw [Complex.norm_mul_cos_arg]
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨z.1, z.2⟩) = z.2
    rw [Complex.norm_mul_sin_arg]

lemma Hp_eq_eucl_sq (hp : 0 < p) (z : ℝ × ℝ) : Hp p z = eucl z ^ 2 * fθ p (angle z) := by
  conv_lhs => rw [← eucl_smul_uvec_angle z]
  rw [Hp_smul hp]; rfl

lemma rayPt_angle (hp : 0 < p) (z : ℝ × ℝ) : rayPt p (Hp p z) (angle z) = z := by
  have hf := fθ_pos hp (angle z)
  have hr : 0 ≤ eucl z := norm_nonneg _
  rw [rayPt, Hp_eq_eucl_sq hp, mul_div_assoc, div_self hf.ne', mul_one, Real.sqrt_sq hr,
    eucl_smul_uvec_angle]

lemma rot90_smul (c : ℝ) (w : ℝ × ℝ) : rot90 (c • w) = c • rot90 w := by
  ext <;> simp [rot90]

lemma dHx_zero (hp : 0 < p) : dHx p 0 = 0 := by simp [dHx, Hp_zero hp]

lemma dHy_zero (hp : 0 < p) : dHy p 0 = 0 := by simp [dHy, Hp_zero hp]

lemma rotField_zero (hp : 0 < p) (g : ℝ → ℝ) : rotField p g 0 = 0 := by
  simp [rotField, dHx_zero hp, dHy_zero hp]

/-- `∂_θ` of the energy-`E` ray point: `J∇H/(2f)`. -/
lemma hasDerivAt_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 < E) (θ : ℝ) :
    HasDerivAt (rayPt p E)
      ((1 / (2 * fθ p θ)) • ((-(dHy p (rayPt p E θ)), dHx p (rayPt p E θ)) : ℝ × ℝ)) θ := by
  have hf := fθ_pos hp θ
  have hl0 : 0 < Real.sqrt (E / fθ p θ) := Real.sqrt_pos.2 (div_pos hE hf)
  have hl2 : Real.sqrt (E / fθ p θ) ^ 2 = E / fθ p θ := Real.sq_sqrt (div_pos hE hf).le
  have h1 : HasDerivAt (fun θ => E / fθ p θ) ((0 * fθ p θ - E * dfθ p θ) / fθ p θ ^ 2) θ :=
    (hasDerivAt_const θ E).div (hasDerivAt_fθ hp θ) hf.ne'
  have h2 := h1.sqrt (div_pos hE hf).ne'
  have h3 := h2.smul (hasDerivAt_uvec θ)
  refine h3.congr_deriv ?_
  have hfr := frame_fst hp θ
  have hsn := frame_snd hp θ
  rw [rayPt, dHx_smul hp hl0.ne', dHy_smul hp hl0.ne']
  generalize Real.sqrt (E / fθ p θ) = l at hl0 hl2 ⊢
  have hE' : E = l ^ 2 * fθ p θ := by rw [hl2]; field_simp
  subst hE'
  rw [← hfr, ← hsn]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, uvec]
    field_simp
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, uvec]
    field_simp
    ring

/-- **The explicit flow** of `v = g(H_p)·(-∂_yH_p, ∂ₓH_p)`: the point `z` keeps its energy
`E = H_p(z)` and its angular time `τ` advances at the constant rate `g(E)`. -/
def flow (p : ℕ) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rayPt p (Hp p z) (Θ p (τ p (angle z) + g (Hp p z) * t))

lemma flow_zero (hp : 0 < p) (g : ℝ → ℝ) (z : ℝ × ℝ) : flow p g 0 z = z := by
  simp only [flow, mul_zero, add_zero, Θ_τ hp, rayPt_angle hp]

/-- Conservation of energy along the flow. -/
lemma Hp_flow (hp : 0 < p) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : Hp p (flow p g t z) = Hp p z :=
  Hp_rayPt hp (Hp_nonneg hp z) _

/-- **The flow solves the ODE** `∂ₜ Φ(t,z) = v(Φ(t,z))`. -/
theorem hasDerivAt_flow (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => flow p P.g t z) (rotField p P.g (flow p P.g t z)) t := by
  rcases (Hp_nonneg hp z).eq_or_lt with hE | hE
  · have h0 : ∀ t, flow p P.g t z = 0 := fun t => by
      simp only [flow, ← hE, zero_div, Real.sqrt_zero, zero_smul, rayPt]
    rw [show (fun t => flow p P.g t z) = fun _ => (0 : ℝ × ℝ) from funext h0, h0 t, rotField_zero hp]
    exact hasDerivAt_const t 0
  · have hs : HasDerivAt (fun t => τ p (angle z) + P.g (Hp p z) * t) (P.g (Hp p z)) t := by
      have := ((hasDerivAt_id t).const_mul (P.g (Hp p z))).const_add (τ p (angle z))
      simpa using this
    have hθ := (hasDerivAt_Θ hp (τ p (angle z) + P.g (Hp p z) * t)).comp t hs
    have h := (hasDerivAt_rayPt hp hE (Θ p (τ p (angle z) + P.g (Hp p z) * t))).scomp t hθ
    refine h.congr_deriv ?_
    have hf := fθ_pos hp (Θ p (τ p (angle z) + P.g (Hp p z) * t))
    rw [rotField, Hp_flow hp]
    simp only [flow]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp

/-- Points whose energy level is not moved (`g(H_p(z)) = 0`) stay fixed. -/
lemma flow_of_g_eq_zero (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 0) (t : ℝ) :
    flow p g t z = z := by
  simp only [flow, hg, zero_mul, add_zero, Θ_τ hp, rayPt_angle hp]

/-- On levels where `g = 1`, advancing by the quarter period applies the quarter-turn. -/
lemma flow_add_Tq (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) (t : ℝ) :
    flow p g (t + Tq p) z = rot90 (flow p g t z) := by
  simp only [flow, hg, one_mul]
  rw [← add_assoc, Θ_add_Tq hp, rayPt, rayPt, uvec_add_pi_div_two, fθ_add_pi_div_two, rot90_smul]

/-- **Exact quarter-turn**: on the energy levels where `g = 1`, the flow at the quarter period
`T_p = τ(π/2)` is the Euclidean counterclockwise quarter-turn. -/
theorem flow_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (Tq p) z = rot90 z := by
  have := flow_add_Tq hp g hg 0
  rwa [zero_add, flow_zero hp] at this

/-- **Exact half-turn**: on the energy levels where `g = 1`, the flow at time `2 T_p` is `z ↦ -z`. -/
theorem flow_two_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (2 * Tq p) z = -z := by
  rw [two_mul, flow_add_Tq hp g hg, flow_Tq_of_g_eq_one hp g hg]
  ext <;> simp [rot90]

/-- The flow fixes every point outside `{H_p ≤ b}`, in particular outside `K_p` and outside the
square `(-1,1)²`. -/
lemma flow_of_Hp_gt (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : P.b < Hp p z) (t : ℝ) :
    flow p P.g t z = z :=
  flow_of_g_eq_zero hp P.g (P.eq_zero_of_ge _ hz.le) t

lemma flow_of_not_mem_square (hp : 0 < p) (P : Profile) {z : ℝ × ℝ}
    (hz : z ∉ rect (-1) 1 (-1) 1) (t : ℝ) : flow p P.g t z = z := by
  apply flow_of_Hp_gt hp P
  by_contra h
  exact hz (Kp_subset_square hp (lt_of_le_of_lt (not_lt.mp h) P.b_lt))

/-- **Uniqueness**: every solution of `γ' = v(γ)` on `ℝ` is a flow line. -/
theorem eq_flow_of_hasDerivAt (hp : 0 < p) (P : Profile) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (rotField p P.g (γ t)) t) : γ = fun t => flow p P.g t (γ 0) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_rotField hp P)
    (contDiff_rotField hp P) (by simp)
  exact ODE_solution_unique_univ (v := fun _ => rotField p P.g) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hγ t, mem_univ _⟩)
    (fun t => ⟨hasDerivAt_flow hp P (γ 0) t, mem_univ _⟩) (t₀ := 0) (flow_zero hp P.g _).symm

/-- **Group law** of the flow. -/
theorem flow_add (hp : 0 < p) (P : Profile) (s t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (s + t) z = flow p P.g s (flow p P.g t z) := by
  have hγ : ∀ u, HasDerivAt (fun u => flow p P.g (u + t) z) (rotField p P.g (flow p P.g (u + t) z)) u :=
    fun u => by
      have := (hasDerivAt_flow hp P z (u + t)).scomp u ((hasDerivAt_id u).add_const t)
      simpa [Function.comp_def] using this
  have := congrFun (eq_flow_of_hasDerivAt hp P hγ) s
  simpa using this

/-- Each time-`t` map of the flow is a bijection of the plane, with inverse the time-`(-t)` map. -/
theorem flow_neg_flow (hp : 0 < p) (P : Profile) (t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (-t) (flow p P.g t z) = z := by
  rw [← flow_add hp P, neg_add_cancel, flow_zero hp]

theorem flow_bijective (hp : 0 < p) (P : Profile) (t : ℝ) : Function.Bijective (flow p P.g t) := by
  refine ⟨fun z w h => ?_, fun w => ⟨flow p P.g (-t) w, ?_⟩⟩
  · have := congrArg (flow p P.g (-t)) h
    rwa [flow_neg_flow hp P, flow_neg_flow hp P] at this
  · have := flow_neg_flow hp P (-t) w
    rwa [neg_neg] at this

end Flow

end Superexponential.Smoothing.Smooth
