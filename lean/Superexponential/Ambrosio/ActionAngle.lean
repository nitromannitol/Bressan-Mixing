import Superexponential.Ambrosio.RLF

/-!
# Action and angle along a trajectory

The uniqueness of the regular Lagrangian flow of the turn field rests on two facts about a
Lipschitz curve `γ` that solves `γ' = u(γ)` at almost every time and spends zero time in a null set
`N` (off which the coordinates below are differentiable):

* `action_const`: a Lipschitz function `R` whose derivative kills `u` off `N` is constant along `γ`;
* `angle_advance`: a function `E` whose derivative along `u` is `ω E` off `N`, and which is
  Lipschitz along `γ`, satisfies `E(γ 1) = exp ω · E(γ 0)`.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio

/-- A real function that is Lipschitz on `[a, b]` with derivative zero at almost every time takes
the same value at `a` and `b`. -/
theorem eq_of_ae_hasDerivAt_zero_Icc {f : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b))
    (hd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt f 0 t) : f b = f a := by
  have hac : AbsolutelyContinuousOnInterval f a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  have h := hac.integral_deriv_eq_sub
  have h0 : ∫ x in a..b, deriv f x = 0 := by
    rw [intervalIntegral.integral_of_le hab]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hd, hne] with t ht htb htI
    exact (ht ⟨htI.1, lt_of_le_of_ne htI.2 htb⟩).deriv
  linarith

/-- Almost every time of `[0, 1]` avoids a set of times of measure zero. -/
theorem ae_not_mem_of_measure_zero {γ : ℝ → Plane} {N : Set Plane}
    (hN : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ N} = 0) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → γ t ∉ N := by
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) hN
  simp only [mem_setOf_eq, not_forall, not_not] at ht
  obtain ⟨h1, h2⟩ := ht
  exact ⟨h1, h2⟩

/-- **The action is conserved.** -/
theorem action_const {u : Plane → Plane} {N : Set Plane} {γ : ℝ → Plane} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc 0 1))
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt γ (u (γ t)) t)
    (hN : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ N} = 0)
    {R : Plane → ℝ} {KR : ℝ≥0} (hR : LipschitzWith KR R)
    (hRd : ∀ p ∉ N, ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt R L p ∧ L (u p) = 0) :
    ∀ b ∈ Icc (0 : ℝ) 1, R (γ b) = R (γ 0) := by
  intro b hb
  refine eq_of_ae_hasDerivAt_zero_Icc hb.1
    ((hR.comp_lipschitzOnWith hγ).mono (Icc_subset_Icc le_rfl hb.2)) ?_
  filter_upwards [hd, ae_not_mem_of_measure_zero hN] with t ht htN htI
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨htI.1, htI.2.trans_le hb.2⟩
  obtain ⟨L, hL, hLu⟩ := hRd (γ t) (htN (Ioo_subset_Icc_self ht1))
  have := hL.comp_hasDerivAt t (ht ht1)
  rw [hLu] at this
  exact this

/-- **The angle advances at a constant rate.** -/
theorem angle_advance {u : Plane → Plane} {N : Set Plane} {γ : ℝ → Plane} (σ : ℝ)
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt γ (u (γ t)) t)
    (hN : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ N} = 0)
    {E : Plane → ℂ} {KE : ℝ≥0} (hEγ : LipschitzOnWith KE (fun t => E (γ t)) (Icc 0 1))
    (hEb : ∀ t ∈ Icc (0 : ℝ) 1, ‖E (γ t)‖ ≤ 1)
    (hEd : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ N →
      ∃ L : Plane →L[ℝ] ℂ, HasFDerivAt E L (γ t) ∧ L (u (γ t)) = (σ : ℂ) * Complex.I * E (γ t)) :
    E (γ 1) = Complex.exp ((σ : ℂ) * Complex.I) * E (γ 0) := by
  set ω : ℂ := (σ : ℂ) * Complex.I
  set F : ℝ → ℂ := fun t => E (γ t) * Complex.exp (-(ω * t))
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (-(ω * t))‖ = 1 := by
    intro t
    rw [Complex.norm_exp]
    simp [ω]
  have hexp_lip : LipschitzWith ‖ω‖₊ (fun t : ℝ => Complex.exp (-(ω * t))) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => ?_) (fun t => ?_)
    · fun_prop
    · have : deriv (fun t : ℝ => Complex.exp (-(ω * t))) t = -ω * Complex.exp (-(ω * t)) := by
        have h := ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul ω).neg.cexp
        simpa [mul_comm] using h.deriv
      rw [this, nnnorm_mul, nnnorm_neg]
      have h1 : ‖Complex.exp (-(ω * t))‖₊ = 1 := by
        ext; simpa using hexp_norm t
      rw [h1, mul_one]
  have hF : LipschitzOnWith (KE + ‖ω‖₊) F (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    simp only [F, dist_eq_norm]
    calc ‖E (γ s) * Complex.exp (-(ω * s)) - E (γ t) * Complex.exp (-(ω * t))‖
        = ‖(E (γ s) - E (γ t)) * Complex.exp (-(ω * s)) +
            E (γ t) * (Complex.exp (-(ω * s)) - Complex.exp (-(ω * t)))‖ := by ring_nf
      _ ≤ ‖E (γ s) - E (γ t)‖ * 1 + 1 * ‖Complex.exp (-(ω * s)) - Complex.exp (-(ω * t))‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, hexp_norm]
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hEb t ht) (norm_nonneg _)
      _ ≤ KE * dist s t + ‖ω‖₊ * dist s t := by
          rw [mul_one, one_mul, ← dist_eq_norm, ← dist_eq_norm]
          exact add_le_add (hEγ.dist_le_mul s hs t ht) (hexp_lip.dist_le_mul s t)
      _ = ((KE + ‖ω‖₊ : ℝ≥0) : ℝ) * dist s t := by push_cast; ring
  have hFd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt F 0 t := by
    filter_upwards [hd, ae_not_mem_of_measure_zero hN] with t ht htN htI
    obtain ⟨L, hL, hLu⟩ := hEd t htI (htN (Ioo_subset_Icc_self htI))
    have h1 : HasDerivAt (fun s => E (γ s)) (ω * E (γ t)) t := by
      have := hL.comp_hasDerivAt t (ht htI)
      rwa [hLu] at this
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(ω * s)))
        (-ω * Complex.exp (-(ω * t))) t := by
      have h := ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul ω).neg.cexp
      simpa [mul_comm] using h
    have := h1.mul h2
    rw [show ω * E (γ t) * Complex.exp (-(ω * t)) + E (γ t) * (-ω * Complex.exp (-(ω * t))) = 0
      by ring] at this
    exact this
  have := eq_of_ae_hasDerivAt_zero_complex hF hFd
  simp only [F, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero] at this
  have hω : Complex.exp ω * Complex.exp (-ω) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc E (γ 1) = E (γ 1) * Complex.exp (-ω) * Complex.exp ω := by
        rw [mul_assoc, mul_comm (Complex.exp (-ω)), hω, mul_one]
    _ = Complex.exp ω * E (γ 0) := by rw [this, mul_comm]

end Superexponential.Ambrosio
