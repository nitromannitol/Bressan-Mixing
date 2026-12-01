import Superexponential.Ambrosio.ODE

/-!
# The variational equation for flows of compactly supported fields

For a `C¹` compactly supported (hence bounded and Lipschitz) autonomous field `f` on a Banach
space, with global flow `Φ`, each map `Φ t` (`0 ≤ t ≤ 1`) is differentiable and its derivative at
`p` is the solution `J t` of the variational equation `J' = Df(Φ t p) ∘ J`, `J 0 = id`.
Adapted from the old library (`PlaneODEVariation.flow_hasFDerivAt`).
-/

noncomputable section

open Set Metric Filter
open scoped NNReal Topology ContDiff

namespace Superexponential.Ambrosio.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order Taylor expansion of a `C¹` compactly supported field holds uniformly. -/
theorem uniform_taylor {f : E → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ z y : E, ‖y‖ ≤ δ → ‖f (z + y) - f z - fderiv ℝ f z y‖ ≤ ε * ‖y‖ := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hu : UniformContinuous (fderiv ℝ f) :=
    (hc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hdf
  obtain ⟨δ₀, hδ₀, hu⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀, fun z y hy => ?_⟩
  have hball : ∀ w ∈ closedBall z (δ₀ / 2), ‖fderiv ℝ f w - fderiv ℝ f z‖ ≤ ε := by
    intro w hw
    rw [mem_closedBall] at hw
    have := hu (a := w) (b := z) (by linarith)
    rw [dist_eq_norm] at this
    exact this.le
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fun w => fderiv ℝ f w)
    (fun w _ => (hf.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
    hball (convex_closedBall _ _) (mem_closedBall_self (half_pos hδ₀).le)
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy)
  simpa using this

variable [CompleteSpace E]

/-- Each map of the flow of a `C¹` compactly supported field is differentiable at `p`; its
derivative solves the variational equation along the trajectory of `p`. -/
theorem flow_hasFDerivAt {f : E → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {K : ℝ≥0}
    (hK : LipschitzWith K f) {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) (p : E) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        HasDerivWithinAt J ((fderiv ℝ f (Φ t p)).comp (J t)) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (Φ t) (J t) p := by
  set A : ℝ → E →L[ℝ] E := fun s => fderiv ℝ f (Φ s p) with hA_def
  have hA : ContinuousOn A (Icc 0 1) :=
    ((hf.continuous_fderiv one_ne_zero).comp (hΦ.continuous_traj p)).continuousOn
  have hAK : ∀ s, ‖A s‖ ≤ K := fun s => norm_fderiv_le_of_lipschitz ℝ hK
  obtain ⟨J, hJ0, hJ⟩ := exists_linear_solution
    (B := fun s => ContinuousLinearMap.compL ℝ E E E (A s))
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA) (C := K)
    (fun s _ => by
      calc ‖ContinuousLinearMap.compL ℝ E E E (A s)‖
          ≤ ‖ContinuousLinearMap.compL ℝ E E E‖ * ‖A s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * K := mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ E E E) (hAK s)
            (norm_nonneg _) zero_le_one
        _ = K := one_mul _)
    (ContinuousLinearMap.id ℝ E)
  simp only [ContinuousLinearMap.compL_apply] at hJ
  refine ⟨J, hJ0, hJ, fun t ht => ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc'
  set G := gronwallBound 0 K 1 t
  set ε := c / (Real.exp K * (|G| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hT⟩ := uniform_taylor hf hc hε
  filter_upwards [Metric.ball_mem_nhds (0:E) (div_pos hδ (Real.exp_pos K))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hd : ∀ s ∈ Icc (0:ℝ) 1, ‖Φ s (p + h) - Φ s p‖ ≤ Real.exp K * ‖h‖ := by
    intro s hs
    have := hΦ.dist_le hK (p + h) p hs.1
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    calc ‖Φ s (p + h) - Φ s p‖ ≤ ‖h‖ * Real.exp (K * s) := this
      _ ≤ ‖h‖ * Real.exp K := by
          gcongr
          nlinarith [hs.2, K.2]
      _ = Real.exp K * ‖h‖ := mul_comm _ _
  have hdδ : ∀ s ∈ Icc (0:ℝ) 1, ‖Φ s (p + h) - Φ s p‖ ≤ δ := fun s hs =>
    (hd s hs).trans (by
      have := (lt_div_iff₀' (Real.exp_pos K)).1 hh
      linarith)
  set e : ℝ → E := fun s => Φ s (p + h) - Φ s p - J s h with he_def
  have he : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt e
      (f (Φ s (p + h)) - f (Φ s p) - A s (J s h)) (Icc 0 1) s := by
    intro s hs
    have hJh : HasDerivWithinAt (fun s => J s h) (A s (J s h)) (Icc 0 1) s := by
      simpa using (hJ s hs).clm_apply (hasDerivWithinAt_const s (Icc (0:ℝ) 1) h)
    exact (((hΦ.2 s (p + h)).hasDerivWithinAt).sub ((hΦ.2 s p).hasDerivWithinAt)).sub hJh
  have hbound : ∀ s ∈ Ico (0:ℝ) 1,
      ‖f (Φ s (p + h)) - f (Φ s p) - A s (J s h)‖ ≤
        K * ‖e s‖ + ε * (Real.exp K * ‖h‖) := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have hsplit : f (Φ s (p + h)) - f (Φ s p) - A s (J s h) =
        (f (Φ s p + (Φ s (p + h) - Φ s p)) - f (Φ s p) - A s (Φ s (p + h) - Φ s p)) +
          A s (e s) := by
      simp only [e, add_sub_cancel, map_sub]
      abel
    rw [hsplit]
    calc _ ≤ ‖f (Φ s p + (Φ s (p + h) - Φ s p)) - f (Φ s p) -
            A s (Φ s (p + h) - Φ s p)‖ + ‖A s (e s)‖ := norm_add_le _ _
      _ ≤ ε * ‖Φ s (p + h) - Φ s p‖ + K * ‖e s‖ := add_le_add (hT (Φ s p) _ (hdδ s hs'))
          (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAK s) (norm_nonneg _)))
      _ ≤ ε * (Real.exp K * ‖h‖) + K * ‖e s‖ := by
          gcongr
          exact hd s hs'
      _ = K * ‖e s‖ + ε * (Real.exp K * ‖h‖) := add_comm _ _
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := 1)
    (δ := 0) (K := K) (ε := ε * (Real.exp K * ‖h‖)) (continuousOn_of_hasDerivWithinAt he)
    (fun s hs => hasDerivWithinAt_Ici (he s (Ico_subset_Icc_self hs)) hs)
    (by simp [e, hΦ.1, hJ0]) hbound t ht
  rw [sub_zero, gronwallBound_zero] at hgr
  have hG : |G| + 1 ≠ 0 := by positivity
  calc ‖Φ t (p + h) - Φ t p - J t h‖ = ‖e t‖ := rfl
    _ ≤ ε * (Real.exp K * ‖h‖) * G := hgr
    _ ≤ ε * (Real.exp K * ‖h‖) * (|G| + 1) := by
        gcongr
        linarith [le_abs_self G]
    _ = c * ‖h‖ := by
        rw [hε_def]
        field_simp

end Superexponential.Ambrosio.ODE
