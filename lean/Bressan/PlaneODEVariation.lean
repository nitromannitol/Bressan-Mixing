import Bressan.PlaneODEBasic

/-! # The variational equation and Liouville's theorem for planar flows

Let `f` be a smooth time-dependent field on the plane that is Lipschitz in space for `0 ≤ t ≤ 1`,
and `Ψ` a flow of `f` on `[0,1]`. Each map `Ψ t` is differentiable, and its derivative at `p` is
the solution `J t` of the variational equation `J' = D f(t, Ψ_t p) ∘ J`, `J 0 = id`. If `f` is
divergence-free then `det J t = 1`, and since `Ψ t` is injective, `Ψ t` preserves area. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology ContDiff
namespace Bressan.PlaneODE

/-! ### Linear equations -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of a normed space onto the closed ball of radius `ρ` about `0`. -/
def ballRetraction (ρ : ℝ) (x : E) : E := min 1 (ρ / ‖x‖) • x

/-- The radial retraction takes values in the ball of radius `ρ`. -/
theorem norm_ballRetraction_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) : ‖ballRetraction ρ x‖ ≤ ρ := by
  unfold ballRetraction
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · simp [norm_eq_zero.1 h.symm, hρ]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    calc min 1 (ρ / ‖x‖) * ‖x‖ ≤ ρ / ‖x‖ * ‖x‖ := by gcongr; exact min_le_right _ _
      _ = ρ := div_mul_cancel₀ _ h.ne'

/-- The radial retraction does not increase the norm. -/
theorem norm_ballRetraction_le_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖ballRetraction ρ x‖ ≤ ‖x‖ := by
  unfold ballRetraction
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The radial retraction fixes the ball of radius `ρ`. -/
theorem ballRetraction_of_norm_le {ρ : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : ballRetraction ρ x = x := by
  unfold ballRetraction
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · simp [norm_eq_zero.1 h.symm]
  · rw [min_eq_left ((one_le_div h).2 hx), one_smul]

private theorem ballRetraction_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    ‖ballRetraction ρ x - ballRetraction ρ y‖ ≤ 2 * ‖x - y‖ := by
  have hsub : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · have y0 : y = 0 := norm_eq_zero.1 hy.symm
    subst y0
    simp only [ballRetraction, smul_zero, sub_zero]
    have := norm_ballRetraction_le_norm hρ x
    unfold ballRetraction at this
    linarith [norm_nonneg x]
  have hx : 0 < ‖x‖ := hy.trans_le hxy
  unfold ballRetraction
  set cx := min 1 (ρ / ‖x‖)
  set cy := min 1 (ρ / ‖y‖)
  have hcx0 : 0 ≤ cx := le_min zero_le_one (by positivity)
  have hcx1 : cx ≤ 1 := min_le_left _ _
  have hcxy : cx ≤ cy := min_le_min_left _ (div_le_div_of_nonneg_left hρ hy hxy)
  have key : (cy - cx) * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
    rcases le_or_gt ‖x‖ ρ with h | h
    · have h1 : cx = 1 := min_eq_left ((one_le_div hx).2 h)
      have h2 : cy = 1 := min_eq_left ((one_le_div hy).2 (hxy.trans h))
      rw [h1, h2]
      linarith
    · have h1 : cx = ρ / ‖x‖ := min_eq_right ((div_le_one hx).2 h.le)
      have h2 : cy * ‖y‖ ≤ ρ := by
        calc cy * ‖y‖ ≤ ρ / ‖y‖ * ‖y‖ := by gcongr; exact min_le_right _ _
          _ = ρ := div_mul_cancel₀ _ hy.ne'
      have h3 : ρ - ρ / ‖x‖ * ‖y‖ = ρ / ‖x‖ * (‖x‖ - ‖y‖) := by field_simp
      have h4 : ρ / ‖x‖ * (‖x‖ - ‖y‖) ≤ ‖x‖ - ‖y‖ :=
        mul_le_of_le_one_left (by linarith) ((div_le_one hx).2 h.le)
      rw [h1] at hcxy ⊢
      nlinarith
  calc ‖cx • x - cy • y‖ = ‖cx • (x - y) + (cx - cy) • y‖ := by
        congr 1
        rw [smul_sub, sub_smul]
        abel
    _ ≤ ‖cx • (x - y)‖ + ‖(cx - cy) • y‖ := norm_add_le _ _
    _ = cx * ‖x - y‖ + (cy - cx) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcx0,
          abs_of_nonpos (by linarith), neg_sub]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by gcongr; linarith
    _ = 2 * ‖x - y‖ := by ring

/-- The radial retraction onto a ball is `2`-Lipschitz. -/
theorem lipschitzWith_ballRetraction {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzWith 2 (ballRetraction (E := E) ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact ballRetraction_sub_le hρ h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact ballRetraction_sub_le hρ h

/-- A linear equation `x' = B(t) x` on a Banach space, with `B` continuous and bounded on `[0,1]`,
has a solution on `[0,1]` from every initial value. -/
theorem exists_linear_solution [CompleteSpace E] {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc 0 1)) {C : ℝ≥0} (hC : ∀ t ∈ Icc (0:ℝ) 1, ‖B t‖ ≤ C) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (B t (x t)) (Icc 0 1) t := by
  set ρ := ‖x₀‖ * Real.exp C + 1
  have hρ : 0 ≤ ρ := by positivity
  let g : ℝ → E → E := fun t y => B t (ballRetraction ρ y)
  have hgc : ∀ y, ContinuousOn (fun t => g t y) (Icc 0 1) := fun y =>
    hB.clm_apply continuousOn_const
  have hgM : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, ‖g t y‖ ≤ C * ρ := fun t ht y =>
    calc ‖g t y‖ ≤ ‖B t‖ * ‖ballRetraction ρ y‖ := (B t).le_opNorm _
      _ ≤ C * ρ := mul_le_mul (hC t ht) (norm_ballRetraction_le hρ y) (norm_nonneg _) C.2
  have hgK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith (C * 2) (g t) := fun t ht => by
    refine ((B t).lipschitz.comp (lipschitzWith_ballRetraction hρ)).weaken ?_
    gcongr
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hC t ht
  obtain ⟨x, hx0, hx⟩ := exists_solution hgc hgM hgK x₀
  have hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖x t‖ ≤ ‖x₀‖ * Real.exp (C * t) := by
    intro t ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (K := C) (ε := 0)
      (δ := ‖x₀‖) (a := 0) (b := 1) (continuousOn_of_hasDerivWithinAt hx)
      (fun s hs => hasDerivWithinAt_Ici (hx s (Ico_subset_Icc_self hs)) hs)
      (by rw [hx0])
      (fun s hs => by
        calc ‖g s (x s)‖ ≤ ‖B s‖ * ‖ballRetraction ρ (x s)‖ := (B s).le_opNorm _
          _ ≤ C * ‖x s‖ := mul_le_mul (hC s (Ico_subset_Icc_self hs))
                (norm_ballRetraction_le_norm hρ _) (norm_nonneg _) C.2
          _ = C * ‖x s‖ + 0 := (add_zero _).symm) t ht
    simpa [gronwallBound_ε0] using this
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hle : ‖x t‖ ≤ ρ := by
    calc ‖x t‖ ≤ ‖x₀‖ * Real.exp (C * t) := hbound t ht
      _ ≤ ‖x₀‖ * Real.exp C := by
          gcongr
          nlinarith [ht.2, C.2]
      _ ≤ ρ := by linarith
  have := hx t ht
  rwa [show g t (x t) = B t (x t) from congrArg (B t) (ballRetraction_of_norm_le hle)] at this

end Linear

/-! ### Coordinates on the plane -/

/-- The first standard basis vector of the plane. -/
abbrev e₀ : Plane := EuclideanSpace.single 0 1
/-- The second standard basis vector of the plane. -/
abbrev e₁ : Plane := EuclideanSpace.single 1 1

/-- The determinant of a linear map of the plane in coordinates. -/
theorem det_plane (B : Plane →L[ℝ] Plane) :
    B.det = B e₀ 0 * B e₁ 1 - B e₁ 0 * B e₀ 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The trace of a linear map of the plane in coordinates. -/
theorem trace_plane (B : Plane →L[ℝ] Plane) :
    LinearMap.trace ℝ Plane B.toLinearMap = B e₀ 0 + B e₁ 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- A coordinate of the image of a vector under a linear map of the plane. -/
theorem apply_plane (B : Plane →L[ℝ] Plane) (x : Plane) (i : Fin 2) :
    B x i = x 0 * B e₀ i + x 1 * B e₁ i := by
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hx]
  simp

/-- If `J' = A ∘ J` on `[0,1]` with `A` trace-free, then `det J` is constant on `[0,1]`. -/
theorem det_eq_of_trace_zero {A J : ℝ → Plane →L[ℝ] Plane}
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt J ((A t).comp (J t)) (Icc 0 1) t)
    (htr : ∀ t ∈ Icc (0:ℝ) 1, LinearMap.trace ℝ Plane (A t).toLinearMap = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, (J t).det = (J 0).det := by
  have hcol : ∀ v : Plane, ∀ i : Fin 2, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => J s v i) (A t (J t v) i) (Icc 0 1) t := by
    intro v i t ht
    have h1 : HasDerivWithinAt (fun s => J s v) (A t (J t v)) (Icc 0 1) t := by
      simpa using (hJ t ht).clm_apply (hasDerivWithinAt_const t (Icc (0:ℝ) 1) v)
    exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
  have hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => (J s).det) 0 (Icc 0 1) t := by
    intro t ht
    simp_rw [det_plane]
    have d := ((hcol e₀ 0 t ht).mul (hcol e₁ 1 t ht)).sub
      ((hcol e₁ 0 t ht).mul (hcol e₀ 1 t ht))
    refine d.congr_deriv ?_
    have tr := htr t ht
    rw [trace_plane] at tr
    rw [apply_plane (A t) (J t e₀) 0, apply_plane (A t) (J t e₀) 1,
      apply_plane (A t) (J t e₁) 0, apply_plane (A t) (J t e₁) 1]
    linear_combination (J t e₀ 0 * J t e₁ 1 - J t e₁ 0 * J t e₀ 1) * tr
  intro t ht
  exact constant_of_has_deriv_right_zero (continuousOn_of_hasDerivWithinAt hD)
    (fun s hs => hasDerivWithinAt_Ici (hD s (Ico_subset_Icc_self hs)) hs) t ht

/-! ### Differentiability of the flow -/

/-- The first-order Taylor expansion of a smooth time-dependent field holds uniformly along a
continuous curve. -/
theorem uniform_taylor {f : ℝ → Plane → Plane} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {γ : ℝ → Plane} (hγ : ContinuousOn γ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ y : Plane, ‖y‖ ≤ δ →
      ‖f s (γ s + y) - f s (γ s) - fderiv ℝ (f s) (γ s) y‖ ≤ ε * ‖y‖ := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  have hS : IsCompact (Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) (R + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ₀, hδ₀, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    (hS.uniformContinuousOn_of_continuous (continuous_fderiv_slice hf).continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun s hs y hy => ?_⟩
  have hball : ∀ z ∈ closedBall (γ s) (min δ₀ 1),
      ‖fderiv ℝ (f s) z - fderiv ℝ (f s) (γ s)‖ ≤ ε := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz1 : (s, z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) (R + 1) := by
      refine ⟨hs, ?_⟩
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖(z - γ s) + γ s‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - γ s‖ + ‖γ s‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add (hz.trans (min_le_right _ _)) (hR s hs)
        _ = R + 1 := add_comm _ _
    have hz2 : (s, γ s) ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) (R + 1) := by
      refine ⟨hs, ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith [hR s hs]
    have hdist : dist (s, z) (s, γ s) ≤ δ₀ := by
      rw [Prod.dist_eq]
      simp only [dist_self]
      exact max_le hδ₀.le (by rw [dist_eq_norm]; exact hz.trans (min_le_left _ _))
    have := hu (s, z) hz1 (s, γ s) hz2 hdist
    rwa [dist_eq_norm] at this
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f s) (f' := fun z => fderiv ℝ (f s) z)
    (fun z _ => ((contDiff_slice hf s).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    hball (convex_closedBall _ _) (mem_closedBall_self (le_min hδ₀.le zero_le_one))
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy)
  simpa using this

/-- With zero initial value, the Grönwall bound is linear in the forcing term. -/
theorem gronwallBound_zero (K ε x : ℝ) : gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- Each map of the flow of a smooth field that is Lipschitz in space is differentiable; its
derivative at `p` solves the variational equation along the trajectory of `p`. -/
theorem flow_hasFDerivAt {f Ψ : ℝ → Plane → Plane} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (f t)) (h0 : ∀ p, Ψ 0 p = p)
    (hΨ : ∀ p, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => Ψ s p) (f t (Ψ t p)) (Icc 0 1) t) (p : Plane) :
    ∃ J : ℝ → Plane →L[ℝ] Plane, J 0 = ContinuousLinearMap.id ℝ Plane ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        HasDerivWithinAt J ((fderiv ℝ (f t) (Ψ t p)).comp (J t)) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (Ψ t) (J t) p := by
  set A : ℝ → Plane →L[ℝ] Plane := fun s => fderiv ℝ (f s) (Ψ s p) with hA_def
  have hγ : ContinuousOn (fun s => Ψ s p) (Icc 0 1) := continuousOn_of_hasDerivWithinAt (hΨ p)
  have hA : ContinuousOn A (Icc 0 1) :=
    (continuous_fderiv_slice hf).comp_continuousOn (continuousOn_id.prodMk hγ)
  have hAK : ∀ s ∈ Icc (0:ℝ) 1, ‖A s‖ ≤ K := fun s hs =>
    norm_fderiv_le_of_lipschitz ℝ (hK s hs)
  obtain ⟨J, hJ0, hJ⟩ := exists_linear_solution
    (B := fun s => ContinuousLinearMap.compL ℝ Plane Plane Plane (A s))
    ((ContinuousLinearMap.compL ℝ Plane Plane Plane).continuous.comp_continuousOn hA) (C := K)
    (fun s hs => by
      calc ‖ContinuousLinearMap.compL ℝ Plane Plane Plane (A s)‖
          ≤ ‖ContinuousLinearMap.compL ℝ Plane Plane Plane‖ * ‖A s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * K := mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ Plane Plane Plane) (hAK s hs) (norm_nonneg _)
            zero_le_one
        _ = K := one_mul _)
    (ContinuousLinearMap.id ℝ Plane)
  simp only [ContinuousLinearMap.compL_apply] at hJ
  refine ⟨J, hJ0, hJ, fun t ht => ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set G := gronwallBound 0 K 1 t
  set ε := c / (Real.exp K * (|G| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hT⟩ := uniform_taylor hf hγ hε
  filter_upwards [Metric.ball_mem_nhds (0:Plane) (div_pos hδ (Real.exp_pos K))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hd : ∀ s ∈ Icc (0:ℝ) 1, ‖Ψ s (p + h) - Ψ s p‖ ≤ Real.exp K * ‖h‖ := by
    intro s hs
    have := dist_le_of_solutions hK (hΨ (p + h)) (hΨ p) s hs
    rw [h0, h0, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    calc ‖Ψ s (p + h) - Ψ s p‖ ≤ ‖h‖ * Real.exp (K * s) := this
      _ ≤ ‖h‖ * Real.exp K := by
          gcongr
          nlinarith [hs.2, K.2]
      _ = Real.exp K * ‖h‖ := mul_comm _ _
  have hdδ : ∀ s ∈ Icc (0:ℝ) 1, ‖Ψ s (p + h) - Ψ s p‖ ≤ δ := fun s hs =>
    (hd s hs).trans (by
      have := (lt_div_iff₀' (Real.exp_pos K)).1 hh
      linarith)
  set e : ℝ → Plane := fun s => Ψ s (p + h) - Ψ s p - J s h with he_def
  have he : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt e
      (f s (Ψ s (p + h)) - f s (Ψ s p) - A s (J s h)) (Icc 0 1) s := by
    intro s hs
    have hJh : HasDerivWithinAt (fun s => J s h) (A s (J s h)) (Icc 0 1) s := by
      simpa using (hJ s hs).clm_apply (hasDerivWithinAt_const s (Icc (0:ℝ) 1) h)
    exact ((hΨ (p + h) s hs).sub (hΨ p s hs)).sub hJh
  have hbound : ∀ s ∈ Ico (0:ℝ) 1,
      ‖f s (Ψ s (p + h)) - f s (Ψ s p) - A s (J s h)‖ ≤
        K * ‖e s‖ + ε * (Real.exp K * ‖h‖) := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have hsplit : f s (Ψ s (p + h)) - f s (Ψ s p) - A s (J s h) =
        (f s (Ψ s p + (Ψ s (p + h) - Ψ s p)) - f s (Ψ s p) - A s (Ψ s (p + h) - Ψ s p)) +
          A s (e s) := by
      simp only [e, add_sub_cancel, map_sub]
      abel
    rw [hsplit]
    calc _ ≤ ‖f s (Ψ s p + (Ψ s (p + h) - Ψ s p)) - f s (Ψ s p) -
            A s (Ψ s (p + h) - Ψ s p)‖ + ‖A s (e s)‖ := norm_add_le _ _
      _ ≤ ε * ‖Ψ s (p + h) - Ψ s p‖ + K * ‖e s‖ := add_le_add (hT s hs' _ (hdδ s hs'))
          (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAK s hs') (norm_nonneg _)))
      _ ≤ ε * (Real.exp K * ‖h‖) + K * ‖e s‖ := by
          gcongr
          exact hd s hs'
      _ = K * ‖e s‖ + ε * (Real.exp K * ‖h‖) := add_comm _ _
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := 1)
    (δ := 0) (K := K) (ε := ε * (Real.exp K * ‖h‖)) (continuousOn_of_hasDerivWithinAt he)
    (fun s hs => hasDerivWithinAt_Ici (he s (Ico_subset_Icc_self hs)) hs)
    (by simp [e, h0, hJ0]) hbound t ht
  rw [sub_zero, gronwallBound_zero] at hgr
  have hG : |G| + 1 ≠ 0 := by positivity
  calc ‖Ψ t (p + h) - Ψ t p - J t h‖ = ‖e t‖ := rfl
    _ ≤ ε * (Real.exp K * ‖h‖) * G := hgr
    _ ≤ ε * (Real.exp K * ‖h‖) * (|G| + 1) := by
        gcongr
        linarith [le_abs_self G]
    _ = c * ‖h‖ := by
        rw [hε_def]
        field_simp

/-- The maps of the flow of a field that is Lipschitz in space are injective. -/
theorem flow_injective {f Ψ : ℝ → Plane → Plane} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (f t)) (h0 : ∀ p, Ψ 0 p = p)
    (hΨ : ∀ p, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => Ψ s p) (f t (Ψ t p)) (Icc 0 1) t) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : Function.Injective (Ψ t) := by
  intro p q hpq
  have := eq_of_eq_at hK (hΨ p) (hΨ q) ht hpq
  simpa [h0] using this

/-- Liouville's theorem: the maps of the flow of a smooth trace-free field that is Lipschitz in
space preserve area. -/
theorem flow_volume_image {f Ψ : ℝ → Plane → Plane} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (f t))
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p,
      LinearMap.trace ℝ Plane (fderiv ℝ (f t) p).toLinearMap = 0)
    (h0 : ∀ p, Ψ 0 p = p)
    (hΨ : ∀ p, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => Ψ s p) (f t (Ψ t p)) (Icc 0 1) t) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ Ω : Set Plane, MeasurableSet Ω → volume (Ψ t '' Ω) = volume Ω := by
  intro t ht Ω hΩ
  have hJ : ∀ p, ∃ L : Plane →L[ℝ] Plane, HasFDerivAt (Ψ t) L p ∧ L.det = 1 := by
    intro p
    obtain ⟨J, hJ0, hJ, hd⟩ := flow_hasFDerivAt hf hK h0 hΨ p
    refine ⟨J t, hd t ht, ?_⟩
    rw [det_eq_of_trace_zero hJ (fun s hs => hdiv s hs _) t ht, hJ0, det_plane]
    simp
  choose L hL hLdet using hJ
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume hΩ
    (fun p _ => (hL p).hasFDerivWithinAt) (flow_injective hK h0 hΨ ht).injOn
  simpa [hLdet] using h.symm

end Bressan.PlaneODE
