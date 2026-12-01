import Superexponential.Ambrosio.TurnUniqueAction

/-!
# The phase along the turn field and along a trajectory

* `phaseDeriv_squareField`: for `0 < sup y < ℓ / 2`, `DE(y) (squareField σ ℓ y) = (iπσ/2) E(y)`
  (the exact case of `phase_speed`).
* `norm_phaseDeriv_le`: `‖DE(y)‖ ≤ π / (2 sup y)`.
* `lipschitzOn_phase_ctr`: if `γ` is `L`-Lipschitz on `[0, 1]` and `sup (ctr (γ t)) = r` with
  `0 < r < 1/2` is constant, then `t ↦ E (ctr (γ t))` is Lipschitz on `[0, 1]`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio.Turn

/-- The phase turns at exactly the speed `iπσ/2` along the field. -/
theorem phaseDeriv_squareField {σ ℓ : ℝ} (hσ : |σ| = 1) {y : Plane} (hy0 : 0 < sup y)
    (hy : sup y < ℓ / 2) :
    phaseDeriv y (squareField σ ℓ y) = ((Real.pi * σ / 2 : ℝ) * Complex.I) * phase y := by
  set R := sup y with hR
  set D := ‖phaseDeriv y (squareField σ ℓ y) - ((Real.pi * σ / 2 : ℝ) * Complex.I) * phase y‖
    with hD
  have key : ∀ δ : ℝ, 0 < δ → 4 * δ ≤ R → R ≤ ℓ / 2 - δ → D ≤ 3 * Real.pi * δ / R := by
    intro δ hδ h4 hy'
    have := phase_speed (σ := σ) (ℓ := ℓ) (δ := δ) (r := R) hσ (y := y) (z := 0) hy0 le_rfl h4
      hy' (by simpa using hδ)
    have e : D = ‖phaseDeriv y (squareField σ ℓ (y - 0)) -
        ((Real.pi * σ / 2 : ℝ) * Complex.I) * phase y‖ := by simp [hD]
    rw [e]; exact this
  by_contra hne
  have hDpos : 0 < D := by
    rw [hD]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hpi := Real.pi_pos
  set δ := min (min (R / 4) (ℓ / 2 - R)) (D * R / (6 * Real.pi)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have h1 : δ ≤ R / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δ ≤ ℓ / 2 - R := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : δ ≤ D * R / (6 * Real.pi) := min_le_right _ _
  have := key δ hδ0 (by linarith) (by linarith)
  have h4 : 3 * Real.pi * δ / R ≤ D / 2 := by
    rw [div_le_iff₀ hy0]
    have : δ * (6 * Real.pi) ≤ D * R := by
      rwa [le_div_iff₀ (by positivity)] at h3
    nlinarith
  linarith

theorem norm_phaseDeriv_apply_le (y h : Plane) (hy : 0 < sup y) :
    ‖phaseDeriv y h‖ ≤ Real.pi / (2 * sup y) * ‖h‖ := by
  rw [phaseDeriv_apply, norm_mul]
  have hcoef : ‖(Real.pi : ℂ) / 4 * Complex.I * phase y / ((sup y ^ 2 : ℝ) : ℂ)‖ =
      Real.pi / 4 / sup y ^ 2 := by
    have e : (Real.pi : ℂ) / 4 * Complex.I * phase y / ((sup y ^ 2 : ℝ) : ℂ) =
        ((Real.pi / 4 / sup y ^ 2 : ℝ) : ℂ) * (Complex.I * phase y) := by
      push_cast; ring
    rw [e, norm_mul, norm_mul, norm_phase, Complex.norm_I, Complex.norm_real, mul_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by have := Real.pi_pos; positivity)]
  rw [hcoef, Complex.norm_real, Real.norm_eq_abs]
  have hc : |y 0 * h 1 - y 1 * h 0| ≤ 2 * sup y * ‖h‖ := by
    calc |y 0 * h 1 - y 1 * h 0| ≤ |y 0 * h 1| + |y 1 * h 0| := abs_sub _ _
      _ = |y 0| * |h 1| + |y 1| * |h 0| := by rw [abs_mul, abs_mul]
      _ ≤ sup y * ‖h‖ + sup y * ‖h‖ :=
          add_le_add (mul_le_mul (abs_le_sup_zero y) (abs_apply_le_norm h 1) (abs_nonneg _)
            hy.le) (mul_le_mul (abs_le_sup_one y) (abs_apply_le_norm h 0) (abs_nonneg _) hy.le)
      _ = 2 * sup y * ‖h‖ := by ring
  calc |y 0 * h 1 - y 1 * h 0| * (Real.pi / 4 / sup y ^ 2)
      ≤ 2 * sup y * ‖h‖ * (Real.pi / 4 / sup y ^ 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Real.pi / (2 * sup y) * ‖h‖ := by field_simp; ring

theorem norm_phaseDeriv_le (y : Plane) (hy : 0 < sup y) : ‖phaseDeriv y‖ ≤ Real.pi / (2 * sup y) :=
  (phaseDeriv y).opNorm_le_bound (by positivity) (norm_phaseDeriv_apply_le y · hy)

/-- If two points of the plane have centered coordinates in `[-r, r]²`, differ by less than
`(1 - 2r)/2`, then their centered coordinates differ by the difference. -/
theorem ctr_sub_eq {a₁ a₂ ℓ r : ℝ} {p q : Plane} (hp : sup (ctr a₁ a₂ ℓ p) ≤ r)
    (hq : sup (ctr a₁ a₂ ℓ q) ≤ r) (h : ‖p - q‖ < 1 - 2 * r) :
    ctr a₁ a₂ ℓ p - ctr a₁ a₂ ℓ q = p - q := by
  ext i
  have hpi : |ctr a₁ a₂ ℓ p i| ≤ r := by
    fin_cases i
    · exact (abs_le_sup_zero _).trans hp
    · exact (abs_le_sup_one _).trans hp
  have hqi : |ctr a₁ a₂ ℓ q i| ≤ r := by
    fin_cases i
    · exact (abs_le_sup_zero _).trans hq
    · exact (abs_le_sup_one _).trans hq
  have hd : |(p - q) i| ≤ ‖p - q‖ := abs_apply_le_norm _ i
  have hm : ∃ m : ℤ, ctr a₁ a₂ ℓ p i - ctr a₁ a₂ ℓ q i - (p - q) i = m := by
    refine ⟨-(nearest (p - liftCenter a₁ a₂ ℓ) i) + nearest (q - liftCenter a₁ a₂ ℓ) i, ?_⟩
    simp only [ctr, rep, PiLp.sub_apply, lattice]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hm
  have hlt : |(m : ℝ)| < 1 := by
    rw [← hm]
    calc |ctr a₁ a₂ ℓ p i - ctr a₁ a₂ ℓ q i - (p - q) i|
        ≤ |ctr a₁ a₂ ℓ p i| + |ctr a₁ a₂ ℓ q i| + |(p - q) i| := by
          calc _ ≤ |ctr a₁ a₂ ℓ p i - ctr a₁ a₂ ℓ q i| + |(p - q) i| := abs_sub _ _
            _ ≤ _ := by gcongr; exact abs_sub _ _
      _ < 1 := by linarith
  have hm0 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero] at hm
  simpa using sub_eq_zero.1 (by linarith : ctr a₁ a₂ ℓ p i - ctr a₁ a₂ ℓ q i - (p - q) i = 0)

/-- Along a Lipschitz curve whose action is constant and `< 1/2`, the phase of the centered
coordinates is Lipschitz. -/
theorem lipschitzOn_phase_ctr {a₁ a₂ ℓ : ℝ} {γ : ℝ → Plane} {Lsp r : ℝ} (hL : 0 < Lsp)
    (hr : 0 < r) (hr2 : r < 1 / 2)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ s‖ ≤ Lsp * |t - s|)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, sup (ctr a₁ a₂ ℓ (γ t)) = r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => phase (ctr a₁ a₂ ℓ (γ t))) (Icc 0 1) := by
  set Δ := min (r / (2 * Lsp)) ((1 - 2 * r) / (2 * Lsp)) with hΔ
  have hΔ0 : 0 < Δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hΔ1 : Δ ≤ r / (2 * Lsp) := min_le_left _ _
  have hΔ2 : Δ ≤ (1 - 2 * r) / (2 * Lsp) := min_le_right _ _
  have hpi := Real.pi_pos
  set C : ℝ := max (Real.pi / r * Lsp) (2 / Δ) with hC
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  refine ⟨C.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm, Real.dist_eq]
  by_cases hst : |s - t| < Δ
  · have hd : ‖γ s - γ t‖ ≤ Lsp * |s - t| := hγ t ht s hs
    have hLΔ1 : Lsp * Δ ≤ r / 2 := by
      calc Lsp * Δ ≤ Lsp * (r / (2 * Lsp)) := mul_le_mul_of_nonneg_left hΔ1 hL.le
        _ = r / 2 := by field_simp
    have hLΔ2 : Lsp * Δ ≤ (1 - 2 * r) / 2 := by
      calc Lsp * Δ ≤ Lsp * ((1 - 2 * r) / (2 * Lsp)) := mul_le_mul_of_nonneg_left hΔ2 hL.le
        _ = (1 - 2 * r) / 2 := by field_simp
    have hsm : Lsp * |s - t| < Lsp * Δ := mul_lt_mul_of_pos_left hst hL
    have hsmall : ‖γ s - γ t‖ < 1 - 2 * r := by linarith
    have hz := ctr_sub_eq (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) (hR s hs).le (hR t ht).le hsmall
    -- mean value inequality on the segment between the two centered points
    set zs := ctr a₁ a₂ ℓ (γ s)
    set zt := ctr a₁ a₂ ℓ (γ t)
    have hseg : ∀ y ∈ segment ℝ zt zs, r / 2 ≤ sup y := by
      intro y hy
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, rfl⟩ := hy
      have h1 : zt = (zt + θ • (zs - zt)) - θ • (zs - zt) := by abel
      have h2 : sup zt ≤ sup (zt + θ • (zs - zt)) + ‖θ • (zs - zt)‖ := by
        conv_lhs => rw [h1]
        exact sup_sub_le _ _
      have h3 : ‖θ • (zs - zt)‖ ≤ ‖zs - zt‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
      have h4 : ‖zs - zt‖ ≤ r / 2 := by rw [hz]; linarith
      have := (hR t ht)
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
        have h := hseg y hy
        refine (norm_phaseDeriv_le y (by linarith)).trans ?_
        rw [div_le_div_iff₀ (by linarith) hr]
        nlinarith)
      (convex_segment _ _) (left_mem_segment ℝ zt zs) (right_mem_segment ℝ zt zs)
    rw [hz] at hmvt
    calc ‖phase zs - phase zt‖ ≤ Real.pi / r * ‖γ s - γ t‖ := hmvt
      _ ≤ Real.pi / r * (Lsp * |s - t|) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = Real.pi / r * Lsp * |s - t| := by ring
      _ ≤ C * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hst' : Δ ≤ |s - t| := not_lt.1 hst
    calc ‖phase (ctr a₁ a₂ ℓ (γ s)) - phase (ctr a₁ a₂ ℓ (γ t))‖
        ≤ ‖phase (ctr a₁ a₂ ℓ (γ s))‖ + ‖phase (ctr a₁ a₂ ℓ (γ t))‖ := _root_.norm_sub_le _ _
      _ = 2 := by rw [norm_phase, norm_phase]; norm_num
      _ ≤ 2 / Δ * |s - t| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΔ0]; nlinarith
      _ ≤ C * |s - t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end Superexponential.Ambrosio.Turn
