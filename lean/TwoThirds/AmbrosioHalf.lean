import TwoThirds.AmbrosioHalfBase

/-!
# Ambrosio's Theorem 6.4 for the half turn (tex 443, 453)

`half_uniqueness`: for a valid `Move.half x₀ y₀ w h`, every regular Lagrangian flow `X` of
`halfField x₀ y₀ w h ∘ project` has the half turn as its time-one map, almost everywhere.

The proof is that of Superexponential's `turnUniqueness`, in the scaled centered coordinates
`z = S Y` of `AmbrosioHalfBase.lean` (a reduction to `turnUniqueness` by the conjugation `diag(w, h)`
does not apply: the conjugated field is periodic for `(1/w)ℤ × (1/h)ℤ`, not `ℤ²`, and it is twice a
square field, whose time-one map is the square flow at time `2`, outside `[0, 1]`). For almost
every `x`, the trajectory `γ = X(·, x)` is Lipschitz, solves `γ' = u(γ)` at almost every time, and
spends zero time in the null set `AmbrosioHalf_N`. The action `sup z` is constant along `γ`
(`action_const`). Outside the rectangle the field vanishes along `γ`, so `γ` is constant. Inside,
the phase `E = phase z` satisfies `E(γ 1) = e^{iπ} E(x) = E(-z x)` (`angle_advance`), so
`z (γ 1) = -z x` (`norm_sub_le`), which is the half turn (`halfFlow_one`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TwoThirds

open Superexponential (Plane project IsRegularLagrangianFlow supNorm)
open Superexponential.Ambrosio (action_const angle_advance)
open Superexponential.Ambrosio.Turn

/-- Along a Lipschitz curve whose action is constant and `< 1/2`, the phase of `z` is Lipschitz. -/
theorem AmbrosioHalf_lipschitzOn_phase (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {γ : ℝ → Plane} {Lsp r : ℝ} (hL : 0 < Lsp) (hr : 0 < r)
    (hr2 : r < 1 / 2)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ s‖ ≤ Lsp * |t - s|)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, sup (AmbrosioHalf_z x₀ y₀ w h (γ t)) = r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => phase (AmbrosioHalf_z x₀ y₀ w h (γ t))) (Icc 0 1) := by
  have hM0 : 0 < 1 / w + 1 / h := add_pos (one_div_pos.2 hw) (one_div_pos.2 hh)
  set M : ℝ := 1 / w + 1 / h with hM
  have hMne := hM0.ne'
  have hLne := hL.ne'
  set Δ := min (r / (2 * Lsp * M)) ((1 - 2 * r) / (2 * Lsp)) with hΔ
  have hΔ0 : 0 < Δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hΔ1 : Δ ≤ r / (2 * Lsp * M) := min_le_left _ _
  have hΔ2 : Δ ≤ (1 - 2 * r) / (2 * Lsp) := min_le_right _ _
  have hpi := Real.pi_pos
  set C : ℝ := max (Real.pi / r * M * Lsp) (2 / Δ) with hC
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  refine ⟨C.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm, Real.dist_eq]
  by_cases hst : |s - t| < Δ
  · have hd : ‖γ s - γ t‖ ≤ Lsp * |s - t| := hγ t ht s hs
    have hsm : Lsp * |s - t| < Lsp * Δ := mul_lt_mul_of_pos_left hst hL
    have hLΔ1 : M * (Lsp * Δ) ≤ r / 2 := by
      have e : M * (Lsp * (r / (2 * Lsp * M))) = r / 2 := by
        first | (field_simp; ring) | field_simp
      calc M * (Lsp * Δ) ≤ M * (Lsp * (r / (2 * Lsp * M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ1 hL.le) hM0.le
        _ = r / 2 := e
    have hLΔ2 : Lsp * Δ ≤ (1 - 2 * r) / 2 := by
      have e : Lsp * ((1 - 2 * r) / (2 * Lsp)) = (1 - 2 * r) / 2 := by
        first | (field_simp; ring) | field_simp
      calc Lsp * Δ ≤ Lsp * ((1 - 2 * r) / (2 * Lsp)) := mul_le_mul_of_nonneg_left hΔ2 hL.le
        _ = (1 - 2 * r) / 2 := e
    have hsmall : ‖γ s - γ t‖ < 1 - 2 * r := by linarith
    have hYle : ∀ u ∈ Icc (0 : ℝ) 1, sup (ctr (x₀ + w / 2) (y₀ + h / 2) 0 (γ u)) ≤ r :=
      fun u hu => (AmbrosioHalf_sup_le hw hw1 hh hh1 _).trans (hR u hu).le
    have hz := ctr_sub_eq (hYle s hs) (hYle t ht) hsmall
    have hdiff : AmbrosioHalf_z x₀ y₀ w h (γ s) - AmbrosioHalf_z x₀ y₀ w h (γ t) =
        AmbrosioHalf_S w h (γ s - γ t) := by
      rw [AmbrosioHalf_z, AmbrosioHalf_z, ← map_sub, hz]
    have hzn : ‖AmbrosioHalf_z x₀ y₀ w h (γ s) - AmbrosioHalf_z x₀ y₀ w h (γ t)‖ ≤
        M * (Lsp * |s - t|) := by
      rw [hdiff]
      exact (AmbrosioHalf_norm_S_le hw hh _).trans (mul_le_mul_of_nonneg_left hd hM0.le)
    set zs := AmbrosioHalf_z x₀ y₀ w h (γ s)
    set zt := AmbrosioHalf_z x₀ y₀ w h (γ t)
    have h4 : ‖zs - zt‖ ≤ r / 2 := by
      have := mul_le_mul_of_nonneg_left hsm.le hM0.le
      linarith
    have hseg : ∀ y ∈ segment ℝ zt zs, r / 2 ≤ sup y := by
      intro y hy
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, rfl⟩ := hy
      have e1 : zt = (zt + θ • (zs - zt)) - θ • (zs - zt) := by abel
      have e2 : sup zt ≤ sup (zt + θ • (zs - zt)) + ‖θ • (zs - zt)‖ := by
        conv_lhs => rw [e1]
        exact sup_sub_le _ _
      have e3 : ‖θ • (zs - zt)‖ ≤ ‖zs - zt‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
      have := hR t ht
      change sup zt = r at this
      show r / 2 ≤ sup (zt + θ • (zs - zt))
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := phase)
      (f' := phaseDeriv) (s := segment ℝ zt zs) (C := Real.pi / r)
      (fun y hy => (hasFDerivAt_phase (fun h0 => by
        have := hseg y hy
        rw [h0] at this
        simp [sup] at this
        linarith)).hasFDerivWithinAt)
      (fun y hy => by
        have hy' := hseg y hy
        refine (norm_phaseDeriv_le y (by linarith)).trans ?_
        rw [div_le_div_iff₀ (by linarith) hr]
        nlinarith)
      (convex_segment _ _) (left_mem_segment ℝ zt zs) (right_mem_segment ℝ zt zs)
    calc ‖phase zs - phase zt‖ ≤ Real.pi / r * ‖zs - zt‖ := hmvt
      _ ≤ Real.pi / r * (M * (Lsp * |s - t|)) := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = Real.pi / r * M * Lsp * |s - t| := by ring
      _ ≤ C * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hst' : Δ ≤ |s - t| := not_lt.1 hst
    calc ‖phase (AmbrosioHalf_z x₀ y₀ w h (γ s)) - phase (AmbrosioHalf_z x₀ y₀ w h (γ t))‖
        ≤ ‖phase (AmbrosioHalf_z x₀ y₀ w h (γ s))‖ + ‖phase (AmbrosioHalf_z x₀ y₀ w h (γ t))‖ :=
          _root_.norm_sub_le _ _
      _ = 2 := by rw [norm_phase, norm_phase]; norm_num
      _ ≤ 2 / Δ * |s - t| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΔ0]; nlinarith
      _ ≤ C * |s - t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- The phase of `-y` is `-E(y)`: two quarter turns. -/
theorem AmbrosioHalf_phase_neg {y : Plane} (hy : y ≠ 0) : phase (-y) = -phase y := by
  have hry : rot 1 y ≠ 0 := by
    intro H
    apply hy
    have e0 := congrArg (fun v : Plane => v 0) H
    have e1 := congrArg (fun v : Plane => v 1) H
    simp [rot, vec] at e0 e1
    ext i; fin_cases i <;> simp [e0, e1]
  have hr : rot 1 (rot 1 y) = -y := by
    ext i; fin_cases i <;> simp [rot, vec]
  have h1 := phase_rot (σ := 1) (Or.inl rfl) hy
  have h2 := phase_rot (σ := 1) (Or.inl rfl) hry
  rw [hr, h1, ← mul_assoc, ← Complex.exp_add] at h2
  calc phase (-y) = Complex.exp (Real.pi * Complex.I) * phase y := by
        rw [h2]; congr 1; congr 1; push_cast; ring
    _ = -phase y := by rw [Complex.exp_pi_mul_I]; ring

theorem AmbrosioHalf_supNorm (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (p : Plane) :
    supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h p)) = sup (AmbrosioHalf_z x₀ y₀ w h p) := by
  rw [AmbrosioHalf_cen, AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh]
  simp only [supNorm, HalfFlow_un, abs_div, abs_of_pos hw, abs_of_pos hh]

/-- Points with the same centered coordinates have the same image in the torus. -/
theorem AmbrosioHalf_project_eq (x₀ y₀ w h : ℝ) {p q : Plane}
    (hc : HalfFlow_cen x₀ y₀ w h p = HalfFlow_cen x₀ y₀ w h q) : project p = project q := by
  have a1 := HalfFlow_coe_fst x₀ y₀ w h p
  have a2 := HalfFlow_coe_fst x₀ y₀ w h q
  have b1 := HalfFlow_coe_snd x₀ y₀ w h p
  have b2 := HalfFlow_coe_snd x₀ y₀ w h q
  rw [hc] at a1 b1
  refine Prod.ext ?_ ?_
  · exact sub_left_inj.mp (a1.symm.trans a2)
  · exact sub_left_inj.mp (b1.symm.trans b2)

/-- Inside the rectangle, `z p = -z x` means that `p` is the half turn of `x`. -/
theorem AmbrosioHalf_map_of_neg {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {p x : Plane} (hin : sup (AmbrosioHalf_z x₀ y₀ w h x) < 1 / 2)
    (hneg : AmbrosioHalf_z x₀ y₀ w h p = -AmbrosioHalf_z x₀ y₀ w h x) :
    project p = (Move.half x₀ y₀ w h).map (project x) := by
  rw [← halfFlow_one hw hw1 hh hh1 x]
  have hs : supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) < 1 / 2 := by
    rw [AmbrosioHalf_supNorm x₀ y₀ hw hh]; exact hin
  have e0 : ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 = -ctr (x₀ + w / 2) (y₀ + h / 2) 0 x 0 := by
    have e := congrArg (fun v : Plane => v 0) hneg
    simp only [AmbrosioHalf_z, AmbrosioHalf_S0, PiLp.neg_apply] at e
    rwa [← neg_div, div_left_inj' hw.ne'] at e
  have e1 : ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 = -ctr (x₀ + w / 2) (y₀ + h / 2) 0 x 1 := by
    have e := congrArg (fun v : Plane => v 1) hneg
    simp only [AmbrosioHalf_z, AmbrosioHalf_S1, PiLp.neg_apply] at e
    rwa [← neg_div, div_left_inj' hh.ne'] at e
  apply AmbrosioHalf_project_eq x₀ y₀ w h
  rw [HalfFlow_cen_flow hw hw1 hh hh1 ⟨zero_le_one, le_rfl⟩, HalfFlow_centered_one hw hh hs,
    AmbrosioHalf_cen, AmbrosioHalf_cen]
  exact Prod.ext (by simp [e0]) (by simp [e1])

/-- Outside the rectangle the half turn is the identity. -/
theorem AmbrosioHalf_map_of_ge {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {x : Plane} (hout : 1 / 2 ≤ sup (AmbrosioHalf_z x₀ y₀ w h x)) :
    (Move.half x₀ y₀ w h).map (project x) = project x := by
  have hm : project x ∉ rect x₀ y₀ w h := fun hm => by
    have := (HalfFlow_mem_rect_iff hw hw1 hh hh1 x).mp hm
    rw [AmbrosioHalf_supNorm x₀ y₀ hw hh] at this
    linarith
  simp only [TwoThirds.Move.map, if_neg hm]

/-- Outside the rectangle the field vanishes. -/
theorem AmbrosioHalf_field_zero (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Plane}
    (hout : 1 / 2 ≤ sup (AmbrosioHalf_z x₀ y₀ w h p)) : halfField x₀ y₀ w h (project p) = 0 := by
  rw [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh] at hout
  show hField w h (HalfFlow_cen x₀ y₀ w h p) = 0
  rw [AmbrosioHalf_cen]
  unfold hField
  rw [if_neg (not_lt.2 hout)]

/-- **Ambrosio's Theorem 6.4 for the half turn** (tex 443, 453): every regular Lagrangian flow of
the field of a valid half turn has the half turn as its time-one map, almost everywhere. -/
theorem half_uniqueness (x₀ y₀ w h : ℝ) (hv : (Move.half x₀ y₀ w h).Valid)
    (X : ℝ → Plane → Plane) (hX : IsRegularLagrangianFlow (halfField x₀ y₀ w h ∘ project) X) :
    ∀ᵐ x, project (X 1 x) = (Move.half x₀ y₀ w h).map (project x) := by
  obtain ⟨hw, hw1, hh, hh1⟩ := hv
  have hNnull := AmbrosioHalf_volume_N (x₀ + w / 2) (y₀ + h / 2) hw hh
  filter_upwards [hX.solves, hX.ae_hasDerivAt_traj, hX.ae_avoid_null hNnull,
    measure_eq_zero_iff_ae_notMem.1 hNnull] with x hsol hdd hav hxN
  set v : Plane → Plane := fun p => halfField x₀ y₀ w h (project p)
  set γ : ℝ → Plane := fun t => X t x with hγ
  have hv_bd : ∀ p, ‖v p‖ ≤ 2 * max w h := fun p => HalfField_hField_norm hw hh _
  have hLsp : 0 < 2 * max w h := by have := le_max_left w h; linarith
  have hγ0 : γ 0 = x := by
    have := (hsol 0 ⟨le_rfl, zero_le_one⟩).2
    simpa using this
  have hlip := lipschitz_of_solves (v := v) (γ := γ) (x := x) hsol hv_bd
  have hlipOn : LipschitzOnWith (2 * max w h).toNNReal γ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hLsp.le]
    exact hlip t ht s hs
  -- the action is constant along the trajectory
  have hact : ∀ t ∈ Icc (0 : ℝ) 1,
      sup (AmbrosioHalf_z x₀ y₀ w h (γ t)) = sup (AmbrosioHalf_z x₀ y₀ w h x) := by
    intro t ht
    have := action_const (u := v) (N := AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h) (γ := γ)
      hlipOn hdd hav (AmbrosioHalf_lipschitz_act x₀ y₀ hw hh)
      (fun p hp => AmbrosioHalf_act_deriv x₀ y₀ hw hh hp) t ht
    rwa [hγ0] at this
  have hxne : sup (AmbrosioHalf_z x₀ y₀ w h x) ≠ 1 / 2 :=
    fun H => hxN (AmbrosioHalf_mem_N_of_sup x₀ y₀ hw hh H)
  rcases lt_or_gt_of_ne hxne with hin | hout
  · -- inside the rectangle
    have hx0 : AmbrosioHalf_z x₀ y₀ w h x ≠ 0 :=
      fun H => hxN (AmbrosioHalf_mem_N_of_zero x₀ y₀ hw hh H)
    have hr0 : 0 < sup (AmbrosioHalf_z x₀ y₀ w h x) := sup_pos hx0
    obtain ⟨K, hK⟩ := AmbrosioHalf_lipschitzOn_phase x₀ y₀ hw hw1 hh hh1 hLsp hr0 hin hlip hact
    have hadv := angle_advance (u := v) (N := AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h)
      (γ := γ) Real.pi hdd hav (E := fun p => phase (AmbrosioHalf_z x₀ y₀ w h p)) hK
      (fun t _ => (norm_phase _).le) (by
        intro t ht hN
        refine AmbrosioHalf_phase_deriv x₀ y₀ hw hh hN ?_ ?_
        · rw [hact t (Ioo_subset_Icc_self ht)]; exact hr0
        · rw [hact t (Ioo_subset_Icc_self ht)]; exact hin)
    rw [hγ0, Complex.exp_pi_mul_I] at hadv
    set y := AmbrosioHalf_z x₀ y₀ w h x with hy
    set y1 := AmbrosioHalf_z x₀ y₀ w h (γ 1) with hy1
    have hsup1 : sup y1 = sup y := hact 1 ⟨zero_le_one, le_rfl⟩
    have hsup0 : sup (0 : Plane) = 0 := by simp [sup]
    have hy1ne : y1 ≠ 0 := by
      intro H; rw [H, hsup0] at hsup1; linarith
    have hneg : -y ≠ 0 := neg_ne_zero.mpr hx0
    have hsupneg : sup (-y) = sup y := by simp only [sup, PiLp.neg_apply, abs_neg]
    have hph : phase y1 = phase (-y) := by
      rw [AmbrosioHalf_phase_neg hx0]; simpa using hadv
    have heq : y1 = -y := by
      have := norm_sub_le hy1ne hneg
      rw [hsup1, hsupneg, hph] at this
      have h0 : ‖y1 - -y‖ ≤ 0 := by simpa using this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    change project (γ 1) = _
    exact AmbrosioHalf_map_of_neg hw hw1 hh hh1 hin heq
  · -- outside the rectangle
    have hzero : ∀ τ ∈ Icc (0 : ℝ) 1, v (γ τ) = 0 := fun τ hτ =>
      AmbrosioHalf_field_zero x₀ y₀ hw hh (by rw [hact τ hτ]; exact hout.le)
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
    rw [h1, AmbrosioHalf_map_of_ge hw hw1 hh hh1 hout.le]

end TwoThirds
