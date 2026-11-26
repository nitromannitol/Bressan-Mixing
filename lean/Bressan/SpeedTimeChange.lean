import Bressan.SpeedFlows

/-! # A change of time that bounds the maximum speed

Section 2, Step 4 of the paper on Conjecture 2. If the speed of a flow is bounded by a smooth
nonnegative function `σ` of time, then `g = σ + δ` is a smooth positive majorant of the speed, and
the new time `s(t) = ∫₀ᵗ g / ∫₀¹ g` gives a field with the same time-one map and the same cost whose
speed is at most `∫₀¹ g` at every time. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Bressan.Speed

/-- The normalized primitive `t ↦ ∫₀ᵗ g / I`. -/
def clock (g : ℝ → ℝ) (I : ℝ) (t : ℝ) : ℝ := (∫ x in (0:ℝ)..t, g x) / I

theorem clock_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (I t : ℝ) :
    HasDerivAt (clock g I) (g t / I) t :=
  ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const I

/-- A smooth increasing bijection `τ` of `ℝ` fixing `0` and `1` whose derivative is `I / g(τ s)`,
the inverse of the clock of a smooth function `g ≥ δ > 0` with `I = ∫₀¹ g`. -/
theorem inverse_clock {g : ℝ → ℝ} (gs : ContDiff ℝ ∞ g) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ t, δ ≤ g t) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ Monotone τ ∧
      ∀ s, HasDerivAt τ ((∫ x in (0:ℝ)..1, g x) / g (τ s)) s := by
  set I := ∫ x in (0:ℝ)..1, g x with hIdef
  have gc : Continuous g := gs.continuous
  have gpos (t : ℝ) : 0 < g t := hδ.trans_le (hg t)
  have Ipos : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos (gc.intervalIntegrable 0 1)
    gpos zero_lt_one
  set S := clock g I with hSdef
  have dS (t : ℝ) : HasDerivAt S (g t / I) t := clock_hasDerivAt gc I t
  have dSpos (t : ℝ) : 0 < g t / I := div_pos (gpos t) Ipos
  have Smono : StrictMono S :=
    strictMono_of_deriv_pos (fun t => by rw [(dS t).deriv]; exact dSpos t)
  have Scont : Continuous S := continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  have Ssmooth : ContDiff ℝ ∞ S := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (dS t).differentiableAt, ?_⟩
    rw [show deriv S = fun t => g t / I from funext fun t => (dS t).deriv]
    exact gs.div_const I
  have S0 : S 0 = 0 := by simp [hSdef, clock]
  have S1 : S 1 = 1 := div_self Ipos.ne'
  have lin : Monotone (fun t => S t - δ / I * t) := by
    have d (t : ℝ) := (dS t).sub ((hasDerivAt_id t).const_mul (δ / I))
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv, mul_one, ← sub_div]
    exact div_nonneg (by linarith [hg t]) Ipos.le
  have rate : 0 < δ / I := div_pos hδ Ipos
  have Ssurj : Function.Surjective S := by
    apply Scont.surjective
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop rate)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h := lin ht
      simp only [S0, mul_zero, sub_zero] at h
      change δ / I * t ≤ S t
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot rate)
      filter_upwards [eventually_le_atBot 0] with t ht
      have h := lin ht
      simp only [S0, mul_zero, sub_zero] at h
      change S t ≤ δ / I * t
      linarith
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective S Smono Ssurj
  have coe_e : (e : ℝ → ℝ) = S := StrictMono.coe_orderIsoOfSurjective S Smono Ssurj
  have Sτ (s : ℝ) : S (e.symm s) = s := by
    rw [← coe_e]; exact e.apply_symm_apply s
  have τS (t : ℝ) : e.symm (S t) = t := by
    rw [← coe_e]; exact e.symm_apply_apply t
  have τsmooth : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) := by
    have h := e.toHomeomorph.contDiff_symm_deriv (f' := fun t => g t / I)
      (fun t => (dSpos t).ne') (fun t => by rw [OrderIso.coe_toHomeomorph, coe_e]; exact dS t)
      (by rw [OrderIso.coe_toHomeomorph, coe_e]; exact Ssmooth)
    rwa [OrderIso.coe_toHomeomorph_symm] at h
  have τ0 : e.symm 0 = 0 := by have h := τS 0; rwa [S0] at h
  have τ1 : e.symm 1 = 1 := by have h := τS 1; rwa [S1] at h
  refine ⟨e.symm, τsmooth, τ0, τ1, e.symm.monotone, fun s => ?_⟩
  have h := HasDerivAt.of_local_left_inverse τsmooth.continuous.continuousAt (dS (e.symm s))
    (dSpos _).ne' (Eventually.of_forall Sτ)
  rwa [inv_div] at h

/-- A change of time turns a bound `V` on the integral of the speed into the bound `V + δ` on the
speed at every time in `[0,1]`. -/
theorem time_change (X : IncompressibleFlow) {V : ℝ} (hX : SpeedIntegralBound X V) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Y : IncompressibleFlow, Y.trajectory 1 = X.trajectory 1 ∧ cost Y = cost X ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖Y.velocity t p‖ ≤ V + δ := by
  obtain ⟨σ, sσ, nσ, bσ, iσ⟩ := hX
  let g := fun t => σ t + δ
  have gs : ContDiff ℝ ∞ g := sσ.add contDiff_const
  have hg (t : ℝ) : δ ≤ g t := le_add_of_nonneg_left (nσ t)
  have gpos (t : ℝ) : 0 < g t := hδ.trans_le (hg t)
  obtain ⟨τ, τsmooth, τ0, τ1, τmono, dτ⟩ := inverse_clock gs hδ hg
  set I := ∫ x in (0:ℝ)..1, g x with hIdef
  have hI : I = (∫ x in (0:ℝ)..1, σ x) + δ := by
    rw [hIdef, intervalIntegral.integral_add (sσ.continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  have Ipos : 0 < I := by
    rw [hI]
    have : 0 ≤ ∫ x in (0:ℝ)..1, σ x := intervalIntegral.integral_nonneg zero_le_one (fun t _ => nσ t)
    linarith
  have deriv_eq (s : ℝ) : deriv τ s = I / g (τ s) := (dτ s).deriv
  have deriv_nonneg (s : ℝ) : 0 ≤ deriv τ s := by
    rw [deriv_eq]; exact div_nonneg Ipos.le (gpos _).le
  have τmem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : τ s ∈ Icc (0:ℝ) 1 :=
    ⟨τ0 ▸ τmono hs.1, τ1 ▸ τmono hs.2⟩
  have dτsmooth : ContDiff ℝ ∞ (deriv τ) := ContDiff.deriv' (n := ∞) (by simpa using τsmooth)
  have τdiff (s : ℝ) : HasDerivAt τ (deriv τ s) s :=
    (τsmooth.differentiable (by simp) s).hasDerivAt
  let Y : IncompressibleFlow :=
    { velocity := fun s p => deriv τ s • X.velocity (τ s) p
      trajectory := fun s p => X.trajectory (τ s) p
      smoothVelocity := by
        have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => deriv τ q.1 • X.velocity (τ q.1) q.2) :=
          (dτsmooth.comp contDiff_fst).smul
            (X.smoothVelocity.comp ((τsmooth.comp contDiff_fst).prodMk contDiff_snd))
        exact h
      smoothTrajectory := X.smoothTrajectory.comp ((τsmooth.comp contDiff_fst).prodMk contDiff_snd)
      periodic := fun t p k => by
        show deriv τ t • X.velocity (τ t) (p + lattice k) = deriv τ t • X.velocity (τ t) p
        rw [X.periodic]
      equivariant := fun t p k => X.equivariant _ _ _
      initial := by
        funext p
        show X.trajectory (τ 0) p = id p
        rw [τ0, X.initial]
      solves := fun s hs p => (X.solves (τ s) (τmem s hs) p).scomp s (τdiff s)
      jacobian := fun s hs p => X.jacobian _ (τmem s hs) p
      preservesArea := fun s hs => X.preservesArea _ (τmem s hs) }
  refine ⟨Y, ?_, ?_, ?_⟩
  · change (fun p => X.trajectory (τ 1) p) = X.trajectory 1
    rw [τ1]
  · have spatial (s : ℝ) : Differentiable ℝ (X.velocity s) :=
      (X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun p : Plane => (s,p)))).differentiable (by simp)
    have dens (s : ℝ) : (∫ p in unitCell,
        gradientSize (fderiv ℝ (fun q => deriv τ s • X.velocity (τ s) q) p)) =
        deriv τ s * Concatenation.density X (τ s) := by
      have hh (p : Plane) : fderiv ℝ (fun q => deriv τ s • X.velocity (τ s) q) p =
          deriv τ s • fderiv ℝ (X.velocity (τ s)) p :=
        ((spatial (τ s) p).hasFDerivAt.const_smul (deriv τ s)).fderiv
      simp_rw [hh, Concatenation.gradientSize_smul, abs_of_nonneg (deriv_nonneg s)]
      rw [integral_const_mul]
      rfl
    change (∫ s in (0:ℝ)..1, ∫ p in unitCell,
        gradientSize (fderiv ℝ (fun q => deriv τ s • X.velocity (τ s) q) p)) =
      ∫ t in (0:ℝ)..1, Concatenation.density X t
    simp_rw [dens]
    have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
      (g := Concatenation.density X) (fun t _ => τdiff t)
      (τsmooth.continuous_deriv (by simp)).continuousOn (Concatenation.density_continuous X)
    rw [τ0, τ1] at h
    simpa only [mul_comm, Function.comp_apply] using h
  · intro s hs p
    change ‖deriv τ s • X.velocity (τ s) p‖ ≤ V + δ
    rw [norm_smul, Real.norm_of_nonneg (deriv_nonneg s), deriv_eq]
    have hv := bσ (τ s) (τmem s hs) p
    have step : I / g (τ s) * ‖X.velocity (τ s) p‖ ≤ I := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (gpos _)]
      have : ‖X.velocity (τ s) p‖ ≤ g (τ s) := hv.trans (le_add_of_nonneg_right hδ.le)
      exact mul_le_mul_of_nonneg_left this Ipos.le
    linarith

end Bressan.Speed
