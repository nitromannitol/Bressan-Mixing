import Superexponential.Ambrosio.TurnUniquePhase

/-!
# Uniqueness of the regular Lagrangian flow of the turn field

`turnUniqueness : TurnUniqueness`. See `TurnUnique.lean` for the plan.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio.Turn

variable {a₁ a₂ ℓ : ℝ}

/-- The phase of the centered coordinates is differentiable along the field of the turn inside the
square, off the diagonals, and turns at speed `iπσ/2`. -/
theorem exists_phase_deriv (ccw : Bool) {p : Plane} (hp : p ∉ diagSet a₁ a₂ ℓ)
    (h0 : 0 < sup (ctr a₁ a₂ ℓ p)) (h1 : sup (ctr a₁ a₂ ℓ p) < ℓ / 2) :
    ∃ L : Plane →L[ℝ] ℂ, HasFDerivAt (fun q => phase (ctr a₁ a₂ ℓ q)) L p ∧
      L (turnField a₁ a₂ ℓ ccw (project p)) =
        ((Real.pi * sgn ccw / 2 : ℝ) : ℂ) * Complex.I * phase (ctr a₁ a₂ ℓ p) := by
  simp only [diagSet, mem_union, mem_setOf_eq, not_or, not_exists] at hp
  obtain ⟨-, hk⟩ := hp
  set c := liftCenter a₁ a₂ ℓ
  set n := nearest (p - c)
  let τ : Plane → Plane := fun q => q - c - lattice n
  have heq := ctr_eventuallyEq a₁ a₂ ℓ hk
  have hcp : ctr a₁ a₂ ℓ p = τ p := heq.self_of_nhds
  have hy : ctr a₁ a₂ ℓ p ≠ 0 := by
    intro h; rw [h] at h0; simp [sup] at h0
  have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ Plane) p :=
    ((hasFDerivAt_id p).sub_const c).sub_const (lattice n)
  have hphase : HasFDerivAt (fun q => phase (τ q))
      ((phaseDeriv (ctr a₁ a₂ ℓ p)).comp (ContinuousLinearMap.id ℝ Plane)) p := by
    have := (hasFDerivAt_phase hy)
    rw [hcp] at this ⊢
    exact this.comp p hτ
  refine ⟨_, hphase.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [heq] with q hq
    show phase (ctr a₁ a₂ ℓ q) = phase (τ q)
    rw [hq]
  · rw [turnField_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    exact phaseDeriv_squareField (abs_sgn ccw) h0 h1

/-- The field of the turn is bounded by `ℓ`. -/
theorem norm_turnField_project_le (ccw : Bool) (hℓ : 0 ≤ ℓ) (p : Plane) :
    ‖turnField a₁ a₂ ℓ ccw (project p)‖ ≤ ℓ := by
  rw [turnField_eq]
  exact norm_squareField_le (abs_sgn ccw) hℓ _

/-- A solution of the integral equation with a field bounded by `L` is `L`-Lipschitz. -/
theorem lipschitz_of_solves {v : Plane → Plane} {γ : ℝ → Plane} {x : Plane} {L : ℝ}
    (hsol : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun τ => v (γ τ)) volume 0 t ∧
      γ t = x + ∫ τ in (0 : ℝ)..t, v (γ τ))
    (hv : ∀ p, ‖v p‖ ≤ L) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ s‖ ≤ L * |t - s| := by
  intro s hs t ht
  obtain ⟨hs1, hs2⟩ := hsol s hs
  obtain ⟨ht1, ht2⟩ := hsol t ht
  have : γ t - γ s = ∫ τ in s..t, v (γ τ) := by
    rw [ht2, hs2, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left ht1 hs1]
  rw [this]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => hv _

end Superexponential.Ambrosio.Turn

namespace Superexponential.Ambrosio

open Turn

/-- **Uniqueness of the regular Lagrangian flow of the turn field** (`TurnUniqueness`). -/
theorem turnUniqueness : TurnUniqueness := by
  intro a₁ a₂ ℓ ccw hℓ hℓ1 X hX
  have hNnull := volume_diagSet a₁ a₂ ℓ
  filter_upwards [hX.solves, hX.ae_hasDerivAt_traj, hX.ae_avoid_null hNnull,
    measure_eq_zero_iff_ae_notMem.1 hNnull,
    measure_eq_zero_iff_ae_notMem.1 (volume_boundarySet a₁ a₂ ℓ)]
    with x hsol hdd hav hxN hxB
  set σ := sgn ccw with hσ
  set v : Plane → Plane := fun p => turnField a₁ a₂ ℓ ccw (project p) with hv
  set γ : ℝ → Plane := fun t => X t x with hγ
  have hv_bd : ∀ p, ‖v p‖ ≤ ℓ := fun p => norm_turnField_project_le ccw hℓ.le p
  have hγ0 : γ 0 = x := by
    have := (hsol 0 ⟨le_rfl, zero_le_one⟩).2
    simpa using this
  have hlip := lipschitz_of_solves (v := v) (γ := γ) (x := x) hsol hv_bd
  have hlipOn : LipschitzOnWith ℓ.toNNReal γ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hℓ.le]
    exact hlip t ht s hs
  -- the action is constant along the trajectory
  have hact : ∀ t ∈ Icc (0 : ℝ) 1, act a₁ a₂ ℓ (γ t) = act a₁ a₂ ℓ x := by
    intro t ht
    have := action_const (u := v) (N := diagSet a₁ a₂ ℓ) (γ := γ) hlipOn hdd hav
      (lipschitzWith_act a₁ a₂ ℓ) (fun p hp => exists_act_deriv ccw hp) t ht
    rwa [hγ0] at this
  have hxsup : act a₁ a₂ ℓ x ≠ ℓ / 2 := fun h => hxB h
  rcases lt_or_gt_of_ne hxsup with hin | hout
  · -- inside the square
    have hxne : ctr a₁ a₂ ℓ x ≠ 0 := by
      intro h
      apply hxN
      left
      simp [h]
    have hr0 : 0 < act a₁ a₂ ℓ x := sup_pos hxne
    set r := act a₁ a₂ ℓ x with hr
    have hr2 : r < 1 / 2 := by linarith
    have hEγ := lipschitzOn_phase_ctr (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) (γ := γ) hℓ hr0 hr2 hlip
      (fun t ht => hact t ht)
    obtain ⟨K, hK⟩ := hEγ
    have hadv := angle_advance (u := v) (N := diagSet a₁ a₂ ℓ) (γ := γ) (Real.pi * σ / 2) hdd hav
      (E := fun p => phase (ctr a₁ a₂ ℓ p)) hK (fun t _ => (norm_phase _).le) (by
        intro t ht hN
        refine exists_phase_deriv ccw hN ?_ ?_
        · have := hact t (Ioo_subset_Icc_self ht); change 0 < act a₁ a₂ ℓ (γ t); rw [this]; exact hr0
        · have := hact t (Ioo_subset_Icc_self ht); change act a₁ a₂ ℓ (γ t) < ℓ / 2
          rw [this]; exact hin)
    rw [hγ0] at hadv
    set y := ctr a₁ a₂ ℓ x with hy
    set y1 := ctr a₁ a₂ ℓ (γ 1) with hy1
    have hsup1 : sup y1 = r := hact 1 ⟨zero_le_one, le_rfl⟩
    have hrot : sup (rot σ y) = r := by rw [sup_rot (abs_sgn ccw)]; rfl
    have hy1ne : y1 ≠ 0 := by
      intro h; rw [h] at hsup1; simp [sup] at hsup1; linarith
    have hrotne : rot σ y ≠ 0 := by
      intro h; rw [h] at hrot; simp [sup] at hrot; linarith
    have hph : phase y1 = phase (rot σ y) := by
      rw [phase_rot (sgn_cases ccw) hxne, ← hσ]
      simpa using hadv
    have heq : y1 = rot σ y := by
      have := norm_sub_le hy1ne hrotne
      rw [hsup1, hrot, hph] at this
      have h0 : ‖y1 - rot σ y‖ ≤ 0 := by simpa using this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have hxm : sup (rep (x - liftCenter a₁ a₂ ℓ)) < ℓ / 2 := hin
    rw [turn_map_of_lt a₁ a₂ ℓ ccw hℓ1 x hxm, project_eq_center_add_rep a₁ a₂ ℓ (X 1 x)]
    change project (liftCenter a₁ a₂ ℓ + y1) = _
    rw [heq]
    rfl
  · -- outside the square
    have hzero : ∀ τ ∈ Icc (0 : ℝ) 1, v (γ τ) = 0 := by
      intro τ hτ
      have h := hact τ hτ
      have hlt : ℓ / 2 < sup (ctr a₁ a₂ ℓ (γ τ)) := by
        change ℓ / 2 < act a₁ a₂ ℓ (γ τ); rw [h]; exact hout
      show turnField a₁ a₂ ℓ ccw (project (γ τ)) = 0
      rw [Turn.turnField_eq]
      unfold squareField
      rw [if_neg (not_lt.2 (by simpa [sup] using hlt.le))]
    have h1 : γ 1 = x := by
      have := (hsol 1 ⟨zero_le_one, le_rfl⟩).2
      change X 1 x = x + ∫ τ in (0 : ℝ)..1, v (γ τ) at this
      have hint : ∫ τ in (0 : ℝ)..1, v (γ τ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : Plane)) (fun τ hτ => by
          rw [uIcc_of_le zero_le_one] at hτ; exact hzero τ hτ)]
        simp
      rw [hint, add_zero] at this
      exact this
    change project (γ 1) = _
    rw [h1, turn_map_of_ge a₁ a₂ ℓ ccw hℓ1 x hout.le]

end Superexponential.Ambrosio
