import Bressan.Statement

/-! # The stream function of a divergence-free field on the plane

Section 3, Step 3 of the paper on Conjecture 2. For a smooth field `u(t, ·)` on the plane, put
`ψ(t,p) = ∫₀¹ (u₂(t,sp) p₁ - u₁(t,sp) p₂) ds`. It is smooth in `(t,p)`, by differentiation under the
integral sign, and if `u(t, ·)` is divergence-free then `∂₁ψ = u₂` and `∂₂ψ = -u₁`, that is,
`∇^⊥ψ = u`, since the integrand of the derivative is the derivative in `s` of
`s (u₂(t,sp) v₁ - u₁(t,sp) v₂)`. Moreover `|ψ(t,p)| ≤ 2 |p| sup |u(t, ·)|`. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Bressan.Separation.Localize

section Parametric

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Differentiation under the integral sign over `[0,1]` for an integrand that is jointly `C¹`. -/
theorem hasFDerivAt_integral_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : H → ℝ → E} (hF : ContDiff ℝ 1 (Function.uncurry F)) (x₀ : H) :
    HasFDerivAt (fun x => ∫ s in (0:ℝ)..1, F x s)
      (∫ s in (0:ℝ)..1, fderiv ℝ (fun y => F y s) x₀) x₀ := by
  have hD : Continuous (fun q : H × ℝ => fderiv ℝ (fun y => F y q.2) q.1) :=
    (ContDiff.fderiv (n := 0) (f := fun (q : H × ℝ) (y : H) => F y q.2) (g := fun q => q.1)
      (hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst
      (by norm_num)).continuous
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hD.continuousOn
  have hFc : Continuous (Function.uncurry F) := hF.continuous
  have hFx : ∀ x, Continuous (F x) := fun x => hFc.comp (continuous_const.prodMk continuous_id)
  have hdiff : ∀ x s, HasFDerivAt (fun y => F y s) (fderiv ℝ (fun y => F y s) x) x := by
    intro x s
    have : ContDiff ℝ 1 (fun y => F y s) := hF.comp (contDiff_id.prodMk contDiff_const)
    exact (this.differentiable one_ne_zero x).hasFDerivAt
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := F) (F' := fun x s => fderiv ℝ (fun y => F y s) x) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (hFx x).aestronglyMeasurable
  · exact (hFx x₀).intervalIntegrable 0 1
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs x hx => hM (x, s) ⟨hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at hs
    exact ⟨hs.1.le, hs.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ x _ => hdiff x s

theorem contDiff_integral_param_nat (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : H → ℝ → E}, ContDiff ℝ ∞ (Function.uncurry F) →
    ContDiff ℝ n (fun x => ∫ s in (0:ℝ)..1, F x s) := by
  induction n with
  | zero =>
    intro E _ _ _ F hF
    exact contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF.continuous 0 1)
  | succ n ih =>
    intro E _ _ _ F hF
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ s in (0:ℝ)..1, fderiv ℝ (fun y => F y s) x, ih ?_,
      fun x => hasFDerivAt_integral_param (hF.of_le (by simp)) x⟩
    exact ContDiff.fderiv (f := fun (q : H × ℝ) (y : H) => F y q.2) (g := fun q => q.1)
      (hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst (by simp)

/-- An integral over `[0,1]` of a smooth function of a parameter is a smooth function of the
parameter. -/
theorem contDiff_integral_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : H → ℝ → E} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0:ℝ)..1, F x s) :=
  contDiff_infty.mpr fun n => contDiff_integral_param_nat n hF

end Parametric

/-- The first coordinate vector of the plane. -/
abbrev e₀ : Plane := EuclideanSpace.single 0 1
/-- The second coordinate vector of the plane. -/
abbrev e₁ : Plane := EuclideanSpace.single 1 1

theorem plane_decomp (v : Plane) : v = v 0 • e₀ + v 1 • e₁ := by
  ext i
  fin_cases i <;> simp

theorem apply_decomp (L : Plane →L[ℝ] Plane) (v : Plane) (i : Fin 2) :
    L v i = v 0 * L e₀ i + v 1 * L e₁ i := by
  conv_lhs => rw [plane_decomp v]
  simp

/-- The divergence is the sum of the two diagonal entries of the Jacobian matrix. -/
theorem divergence_eq (f : Plane → Plane) (p : Plane) :
    divergence f p = fderiv ℝ f p e₀ 0 + fderiv ℝ f p e₁ 1 := by
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The coordinate functional `p ↦ p i` of the plane. -/
abbrev coordCLM (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coord_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- The stream function `ψ(t,p) = ∫₀¹ (u₂(t,sp) p₁ - u₁(t,sp) p₂) ds`. -/
def streamFunction (u : ℝ → Plane → Plane) (t : ℝ) (p : Plane) : ℝ :=
  ∫ s in (0:ℝ)..1, (u t (s • p) 1 * p 0 - u t (s • p) 0 * p 1)

theorem contDiff_coord {n : WithTop ℕ∞} (i : Fin 2) : ContDiff ℝ n (fun p : Plane => p i) :=
  (coordCLM i).contDiff

theorem streamFunction_smooth {u : ℝ → Plane → Plane} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (streamFunction u)) := by
  have hU : ContDiff ℝ ∞ (fun z : (ℝ × Plane) × ℝ => u z.1.1 (z.2 • z.1.2)) :=
    hu.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  have hF : ContDiff ℝ ∞ (Function.uncurry fun (x : ℝ × Plane) (s : ℝ) =>
      u x.1 (s • x.2) 1 * x.2 0 - u x.1 (s • x.2) 0 * x.2 1) := by
    refine ((((contDiff_coord 1).comp hU).mul ((contDiff_coord 0).comp
      (contDiff_snd.comp contDiff_fst))).sub (((contDiff_coord 0).comp hU).mul
      ((contDiff_coord 1).comp (contDiff_snd.comp contDiff_fst))))
  exact contDiff_integral_param hF

/-- The stream function of a divergence-free field `u(t, ·)` has gradient `(u₂, -u₁)`. -/
theorem streamFunction_hasFDerivAt {u : ℝ → Plane → Plane}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) {t : ℝ} (hdiv : ∀ p, divergence (u t) p = 0)
    (p : Plane) :
    HasFDerivAt (streamFunction u t)
      (u t p 1 • coordCLM 0 - u t p 0 • coordCLM 1) p := by
  set f := u t with hf_def
  have hf : ContDiff ℝ ∞ f := hu.comp (contDiff_const.prodMk contDiff_id)
  have hfd : ∀ q, HasFDerivAt f (fderiv ℝ f q) q :=
    fun q => (hf.differentiable (by simp) q).hasFDerivAt
  set F : Plane → ℝ → ℝ := fun q s => f (s • q) 1 * q 0 - f (s • q) 0 * q 1 with hF_def
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hU : ContDiff ℝ ∞ (fun z : Plane × ℝ => f (z.2 • z.1)) :=
      hf.comp (contDiff_snd.smul contDiff_fst)
    exact (((contDiff_coord 1).comp hU).mul ((contDiff_coord 0).comp contDiff_fst)).sub
      (((contDiff_coord 0).comp hU).mul ((contDiff_coord 1).comp contDiff_fst))
  have h : HasFDerivAt (streamFunction u t) (∫ s in (0:ℝ)..1, fderiv ℝ (fun y => F y s) p) p :=
    hasFDerivAt_integral_param (hF.of_le (by simp)) p
  refine h.congr_fderiv ?_
  -- The derivative of the integrand in the direction `v`.
  have hDF : ∀ s v, fderiv ℝ (fun y => F y s) p v =
      s * (fderiv ℝ f (s • p) v 1 * p 0 - fderiv ℝ f (s • p) v 0 * p 1) +
        (f (s • p) 1 * v 0 - f (s • p) 0 * v 1) := by
    intro s v
    have hs : HasFDerivAt (fun q : Plane => f (s • q))
        ((fderiv ℝ f (s • p)).comp (s • ContinuousLinearMap.id ℝ Plane)) p :=
      (hfd (s • p)).comp p ((hasFDerivAt_id p).const_smul s)
    have hc : ∀ i : Fin 2, HasFDerivAt (fun q : Plane => q i)
        (coordCLM i) p :=
      fun i => (coordCLM i).hasFDerivAt
    have hi : ∀ i : Fin 2, HasFDerivAt (fun q : Plane => f (s • q) i)
        ((coordCLM i).comp
          ((fderiv ℝ f (s • p)).comp (s • ContinuousLinearMap.id ℝ Plane))) p :=
      fun i => (coordCLM i).hasFDerivAt.comp p hs
    have hFs : HasFDerivAt (fun y => F y s) _ p := ((hi 1).mul (hc 0)).sub ((hi 0).mul (hc 1))
    rw [hFs.fderiv]
    simp
    ring
  -- It is the derivative in `s` of `s (u₂(t,sp) v₁ - u₁(t,sp) v₂)`.
  have hg : ∀ (v : Plane) (s : ℝ), HasDerivAt (fun s : ℝ => s * (f (s • p) 1 * v 0 - f (s • p) 0 * v 1))
      ((f (s • p) 1 * v 0 - f (s • p) 0 * v 1) +
        s * (fderiv ℝ f (s • p) p 1 * v 0 - fderiv ℝ f (s • p) p 0 * v 1)) s := by
    intro v s
    have hl : HasDerivAt (fun s : ℝ => f (s • p)) (fderiv ℝ f (s • p) p) s := by
      have h1 : HasDerivAt (fun s : ℝ => s • p) p s := by
        simpa using (hasDerivAt_id s).smul_const p
      exact (hfd (s • p)).comp_hasDerivAt s h1
    have hli : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => f (s • p) i) (fderiv ℝ f (s • p) p i) s :=
      fun i => (coordCLM i).hasFDerivAt.comp_hasDerivAt s hl
    have h2 : HasDerivAt (fun s : ℝ => s * (f (s • p) 1 * v 0 - f (s • p) 0 * v 1)) _ s :=
      (hasDerivAt_id s).mul (((hli 1).mul_const (v 0)).sub ((hli 0).mul_const (v 1)))
    refine h2.congr_deriv ?_
    simp
  have closed : ∀ (v : Plane) (s : ℝ), fderiv ℝ (fun y => F y s) p v =
      (f (s • p) 1 * v 0 - f (s • p) 0 * v 1) +
        s * (fderiv ℝ f (s • p) p 1 * v 0 - fderiv ℝ f (s • p) p 0 * v 1) := by
    intro v s
    have tr := hdiv (s • p)
    rw [divergence_eq] at tr
    rw [hDF, apply_decomp (fderiv ℝ f (s • p)) v 0, apply_decomp (fderiv ℝ f (s • p)) v 1,
      apply_decomp (fderiv ℝ f (s • p)) p 0, apply_decomp (fderiv ℝ f (s • p)) p 1]
    linear_combination (s * (p 0 * v 1 - p 1 * v 0)) * tr
  have hcont : Continuous (fun s => fderiv ℝ (fun y => F y s) p) :=
    (ContDiff.fderiv (n := 0) (f := fun (s : ℝ) (y : Plane) => F y s) (g := fun _ => p)
      (hF.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const (by simp)).continuous
  have hfc : Continuous (fun s : ℝ => fderiv ℝ f (s • p)) :=
    (hf.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1) v]
  simp_rw [closed v]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg v s)]
  · simp
  · apply Continuous.intervalIntegrable
    have c1 : Continuous (fun s : ℝ => f (s • p)) := hf.continuous.comp (continuous_id.smul continuous_const)
    have c2 : Continuous (fun s : ℝ => fderiv ℝ f (s • p) p) :=
      (ContinuousLinearMap.apply ℝ Plane p).continuous.comp hfc
    have cc : ∀ i : Fin 2, Continuous (fun x : Plane => x i) := fun i => (contDiff_coord (n := 0) i).continuous
    exact (((cc 1).comp c1).mul continuous_const |>.sub (((cc 0).comp c1).mul continuous_const)).add
      (continuous_id.mul ((((cc 1).comp c2).mul continuous_const).sub (((cc 0).comp c2).mul continuous_const)))

/-- The stream function is bounded by twice the distance to the origin times the speed. -/
theorem streamFunction_bound {u : ℝ → Plane → Plane} {t V : ℝ} (hV : ∀ p, ‖u t p‖ ≤ V)
    (p : Plane) : |streamFunction u t p| ≤ 2 * ‖p‖ * V := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun s => u t (s • p) 1 * p 0 - u t (s • p) 0 * p 1) (C := 2 * ‖p‖ * V) ?_
  · simpa [streamFunction] using h
  intro s _
  have a1 := coord_le_norm (u t (s • p)) 1
  have a0 := coord_le_norm (u t (s • p)) 0
  have b0 := coord_le_norm p 0
  have b1 := coord_le_norm p 1
  have hv := hV (s • p)
  rw [Real.norm_eq_abs]
  calc |u t (s • p) 1 * p 0 - u t (s • p) 0 * p 1|
      ≤ |u t (s • p) 1| * |p 0| + |u t (s • p) 0| * |p 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ V * ‖p‖ + V * ‖p‖ := by
        gcongr <;> nlinarith [abs_nonneg (u t (s • p) 1), abs_nonneg (u t (s • p) 0),
          abs_nonneg (p 0), abs_nonneg (p 1), norm_nonneg p]
    _ = 2 * ‖p‖ * V := by ring

end Bressan.Separation.Localize
