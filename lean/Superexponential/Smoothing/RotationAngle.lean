import Superexponential.Smoothing.RoundedSquare

/-! Adapted from `lean/Bressan/RotationAngle.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Superexponential.Smoothing.Smooth

/-! ## Part E. The flow of the rotation field and the exact quarter-turn -/

section Flow

open scoped ContDiff
open Real

variable {p : ℕ}

/-- The unit vector `(cos θ, sin θ)`. -/
def uvec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The angular profile `f(θ) = H_p(cos θ, sin θ)`. -/
def fθ (p : ℕ) (θ : ℝ) : ℝ := Hp p (uvec θ)

lemma uvec_add_pi_div_two (θ : ℝ) : uvec (θ + π / 2) = rot90 (uvec θ) := by
  simp [uvec, rot90, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma uvec_ne_zero (θ : ℝ) : uvec θ ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.cos_sq_add_sin_sq θ
  rw [h1, h2] at this; norm_num at this

lemma fθ_add_pi_div_two (p : ℕ) (θ : ℝ) : fθ p (θ + π / 2) = fθ p θ := by
  simp only [fθ, uvec_add_pi_div_two, Hp_rot90]

lemma fθ_le_half (hp : 0 < p) (θ : ℝ) : fθ p θ ≤ 1 / 2 := by
  rw [fθ, Hp_le_half_iff hp, ← pow_le_pow_iff_left₀ (Np_nonneg _ _) zero_le_one (by omega : 2 * p ≠ 0),
    Np_pow hp, one_pow]
  have h1 : Real.cos θ ^ (2 * p) ≤ Real.cos θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.cos_sq_le_one θ) (by omega)
  have h2 : Real.sin θ ^ (2 * p) ≤ Real.sin θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.sin_sq_le_one θ) (by omega)
  have := Real.cos_sq_add_sin_sq θ
  show Real.cos θ ^ (2 * p) + Real.sin θ ^ (2 * p) ≤ 1
  linarith

lemma quarter_le_fθ (hp : 0 < p) (θ : ℝ) : 1 / 4 ≤ fθ p θ := by
  rw [fθ, Hp_eq hp]
  have h1 := abs_fst_le_Np hp (uvec θ)
  have h2 := abs_snd_le_Np hp (uvec θ)
  have c1 : Real.cos θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have c2 : Real.sin θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have := Real.cos_sq_add_sin_sq θ
  linarith

lemma fθ_pos (hp : 0 < p) (θ : ℝ) : 0 < fθ p θ := lt_of_lt_of_le (by norm_num) (quarter_le_fθ hp θ)

lemma continuous_uvec : Continuous uvec := Real.continuous_cos.prodMk Real.continuous_sin

lemma continuous_fθ (p : ℕ) : Continuous (fθ p) := (continuous_Hp p).comp continuous_uvec

lemma hasDerivAt_uvec (θ : ℝ) : HasDerivAt uvec (-Real.sin θ, Real.cos θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

/-- The Fréchet derivative of `H_p` away from the origin is `w ↦ w₁ ∂ₓH + w₂ ∂_yH`. -/
lemma hasFDerivAt_Hp (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) :
    HasFDerivAt (Hp p) (fderiv ℝ (Hp p) z) z :=
  ((contDiffAt_Hp hp hz).differentiableAt (by simp)).hasFDerivAt

lemma fderiv_Hp_apply (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) (w : ℝ × ℝ) :
    fderiv ℝ (Hp p) z w = w.1 * dHx p z + w.2 * dHy p z := by
  obtain ⟨x, y⟩ := z
  have e1 : fderiv ℝ (Hp p) (x, y) (1, 0) = dHx p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt x hc
    exact h.unique (hasDerivAt_Hp_x hp hz)
  have e2 : fderiv ℝ (Hp p) (x, y) (0, 1) = dHy p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt y hc
    exact h.unique (hasDerivAt_Hp_y hp hz)
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]

/-- The derivative of the angular profile. -/
def dfθ (p : ℕ) (θ : ℝ) : ℝ := -Real.sin θ * dHx p (uvec θ) + Real.cos θ * dHy p (uvec θ)

lemma hasDerivAt_fθ (hp : 0 < p) (θ : ℝ) : HasDerivAt (fθ p) (dfθ p θ) θ := by
  have h := (hasFDerivAt_Hp hp (uvec_ne_zero θ)).comp_hasDerivAt θ (hasDerivAt_uvec θ)
  rw [fderiv_Hp_apply hp (uvec_ne_zero θ)] at h
  exact h

/-- Euler's identity on the unit circle: `cos θ ∂ₓH + sin θ ∂_yH = 2 f(θ)`. -/
lemma euler_uvec (hp : 0 < p) (θ : ℝ) :
    Real.cos θ * dHx p (uvec θ) + Real.sin θ * dHy p (uvec θ) = 2 * fθ p θ :=
  euler_Hp hp (uvec θ)

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (first component). -/
lemma frame_fst (hp : 0 < p) (θ : ℝ) :
    dfθ p θ * Real.cos θ + 2 * fθ p θ * Real.sin θ = dHy p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.sin θ) * euler_uvec hp θ + dHy p (uvec θ) * Real.cos_sq_add_sin_sq θ

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (second component). -/
lemma frame_snd (hp : 0 < p) (θ : ℝ) :
    -(dfθ p θ * Real.sin θ) + 2 * fθ p θ * Real.cos θ = dHx p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.cos θ) * euler_uvec hp θ + dHx p (uvec θ) * Real.cos_sq_add_sin_sq θ

lemma sP_smul (p : ℕ) (c : ℝ) (z : ℝ × ℝ) : sP p (c • z) = c ^ (2 * p) * sP p z := by
  simp only [sP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]; ring

/-- Degree-one homogeneity of `∂ₓH_p`. -/
lemma dHx_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHx p (c • z) = c * dHx p z := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx
  rw [Hp_smul hp, sP_smul, e1]
  simp only [Prod.smul_fst, smul_eq_mul, mul_pow]
  rcases eq_or_ne (sP (k + 1) z) 0 with h | h
  · simp [h]
  · field_simp
    ring

lemma dHy_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHy p (c • z) = c * dHy p z := by
  rw [dHy_eq_dHx_swap, dHy_eq_dHx_swap, show (c • z).swap = c • z.swap from rfl, dHx_smul hp hc]

/-! ### Angular time and its inverse -/

/-- The angular time `τ(θ) = ∫₀^θ dφ / (2 f(φ))` needed by the flow of `H_p` to turn from angle `0`
to angle `θ`. -/
def τ (p : ℕ) (θ : ℝ) : ℝ := ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ)

/-- The quarter period `T_p = τ(π/2)`. -/
def Tq (p : ℕ) : ℝ := τ p (π / 2)

lemma continuous_inv_fθ (hp : 0 < p) : Continuous fun φ => 1 / (2 * fθ p φ) :=
  continuous_const.div (continuous_const.mul (continuous_fθ p))
    (fun φ => by have := fθ_pos hp φ; positivity)

lemma hasDerivAt_τ (hp : 0 < p) (θ : ℝ) : HasDerivAt (τ p) (1 / (2 * fθ p θ)) θ :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_inv_fθ hp).intervalIntegrable _ _)
    ((continuous_inv_fθ hp).stronglyMeasurableAtFilter _ _) (continuous_inv_fθ hp).continuousAt

lemma continuous_τ (hp : 0 < p) : Continuous (τ p) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_τ hp θ).continuousAt

lemma τ_strictMono (hp : 0 < p) : StrictMono (τ p) := by
  apply strictMono_of_deriv_pos
  intro θ
  rw [(hasDerivAt_τ hp θ).deriv]
  have := fθ_pos hp θ
  positivity

lemma τ_add_pi_div_two (hp : 0 < p) (θ : ℝ) : τ p (θ + π / 2) = τ p θ + Tq p := by
  have hint := continuous_inv_fθ (p := p) hp
  unfold τ Tq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hint.intervalIntegrable _ _)
    (hint.intervalIntegrable _ _)]
  have : ∫ φ in (π / 2)..(θ + π / 2), 1 / (2 * fθ p φ) = ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ) := by
    have h := intervalIntegral.integral_comp_add_right (fun φ => 1 / (2 * fθ p φ)) (π / 2)
      (a := 0) (b := θ)
    simp only [zero_add] at h
    rw [← h]
    congr 1
    funext φ
    rw [fθ_add_pi_div_two]
  rw [this, add_comm]
  rfl

lemma le_τ (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) : θ ≤ τ p θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    ((continuous_inv_fθ hp).intervalIntegrable 0 θ) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

lemma τ_le (hp : 0 < p) {θ : ℝ} (hθ : θ ≤ 0) : τ p θ ≤ θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) θ 0)
    ((continuous_inv_fθ hp).intervalIntegrable θ 0) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  unfold τ
  rw [intervalIntegral.integral_symm]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith

lemma τ_surjective (hp : 0 < p) : Function.Surjective (τ p) := by
  apply (continuous_τ hp).surjective
  · exact Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_atTop.2 ⟨0, fun θ hθ => le_τ hp hθ⟩) Filter.tendsto_id
  · exact Filter.tendsto_atBot_mono' Filter.atBot
      (Filter.eventually_atBot.2 ⟨0, fun θ hθ => τ_le hp hθ⟩) Filter.tendsto_id

lemma Tq_pos (hp : 0 < p) : 0 < Tq p :=
  lt_of_lt_of_le (by positivity) (le_τ hp (by positivity : (0 : ℝ) ≤ π / 2))

/-- The quarter period is at most `π`. -/
lemma Tq_le_pi (hp : 0 < p) : Tq p ≤ π := by
  have h := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    ((continuous_inv_fθ hp).intervalIntegrable (μ := volume) 0 (π / 2))
    (continuous_const.intervalIntegrable 0 (π / 2)) (g := fun _ => (2 : ℝ))
    (fun φ _ => by
      have h1 := quarter_le_fθ hp φ
      rw [div_le_iff₀ (by linarith)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Tq τ
  linarith

/-- The inverse `Θ = τ⁻¹` of the angular time. -/
def Θ (p : ℕ) (s : ℝ) : ℝ := Function.invFun (τ p) s

lemma τ_Θ (hp : 0 < p) (s : ℝ) : τ p (Θ p s) = s := Function.invFun_eq (τ_surjective hp s)

lemma Θ_τ (hp : 0 < p) (θ : ℝ) : Θ p (τ p θ) = θ :=
  Function.leftInverse_invFun (τ_strictMono hp).injective θ

lemma continuous_Θ (hp : 0 < p) : Continuous (Θ p) := by
  set e := StrictMono.orderIsoOfSurjective (τ p) (τ_strictMono hp) (τ_surjective hp)
  have : Θ p = ⇑e.symm := by
    funext s
    have h1 : τ p (e.symm s) = s := by
      have := e.apply_symm_apply s
      rwa [StrictMono.coe_orderIsoOfSurjective] at this
    rw [← h1, Θ_τ hp, h1]
  rw [this]; exact e.symm.continuous

lemma hasDerivAt_Θ (hp : 0 < p) (s : ℝ) : HasDerivAt (Θ p) (2 * fθ p (Θ p s)) s := by
  have h := HasDerivAt.of_local_left_inverse (continuous_Θ hp).continuousAt (hasDerivAt_τ hp (Θ p s))
    (by have := fθ_pos hp (Θ p s); positivity) (Filter.Eventually.of_forall (τ_Θ hp))
  rwa [one_div, inv_inv] at h

lemma Θ_add_Tq (hp : 0 < p) (s : ℝ) : Θ p (s + Tq p) = Θ p s + π / 2 := by
  have : s + Tq p = τ p (Θ p s + π / 2) := by rw [τ_add_pi_div_two hp, τ_Θ hp]
  rw [this, Θ_τ hp]

end Flow

end Superexponential.Smoothing.Smooth
