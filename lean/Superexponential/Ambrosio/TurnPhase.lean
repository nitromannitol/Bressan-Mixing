import Superexponential.Ambrosio.TurnCoords

/-!
# Stability of the turn: geometry of the phase (part A)

Facts 1–3 of the proof of `TurnStability`: the phase `E = exp (2πi Θ)` is `C¹` off the origin with
`DE(y) h = (iπ/4) E(y) (y₀ h₁ - y₁ h₀) / R(y)²`; its speed along the field of the turn is
`iπσ/2`, up to an error `C δ / r` for the field evaluated at a point at distance `δ`; and `(R, E)`
reconstructs the point.
-/

noncomputable section

open Set

namespace Superexponential.Ambrosio.Turn

/-! ## The derivative of the phase pieces -/

/-- The derivative of the coordinate ratio `y_j / y_i`. -/
theorem hasFDerivAt_ratio (i j : Fin 2) {y : Plane} (hi : y i ≠ 0) :
    HasFDerivAt (fun y : Plane => y j / y i)
      ((y i)⁻¹ • EuclideanSpace.proj j - (y j / (y i) ^ 2) • EuclideanSpace.proj i :
        Plane →L[ℝ] ℝ) y := by
  have hi' : HasFDerivAt (fun y : Plane => y i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have hj' : HasFDerivAt (fun y : Plane => y j) (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Plane => (y i)⁻¹)
      ((-(y i ^ 2)⁻¹) • EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y :=
    (hasDerivAt_inv hi).comp_hasFDerivAt y hi'
  have h := hj'.mul hinv
  have e : (fun y : Plane => y j / y i) = (fun y : Plane => y j) * fun y : Plane => (y i)⁻¹ := by
    funext z; simp [div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  ext z; simp [div_eq_mul_inv]; ring

theorem hasFDerivAt_cexp_angle {θ : Plane → ℝ} {θ' : Plane →L[ℝ] ℝ} {y : Plane}
    (h : HasFDerivAt θ θ' y) :
    HasFDerivAt (fun y => Complex.exp (2 * Real.pi * Complex.I * (θ y : ℂ)))
      (θ'.smulRight
        (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (θ y : ℂ)))) y := by
  have h1 : HasFDerivAt (fun y => (θ y : ℂ)) (Complex.ofRealCLM.comp θ') y :=
    Complex.ofRealCLM.hasFDerivAt.comp y h
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I)).cexp
  refine h2.congr_fderiv ?_
  ext z
  simp
  ring

/-- The cross product `y × h = y₀ h₁ - y₁ h₀` as a continuous linear form in `h`. -/
def cross (y : Plane) : Plane →L[ℝ] ℝ :=
  y 0 • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) - y 1 • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)

theorem cross_apply (y h : Plane) : cross y h = y 0 * h 1 - y 1 * h 0 := by
  simp [cross]

/-- The branch of the angle valid on `|y₁| ≤ |y₀|`. -/
def angleA (y : Plane) : ℝ := (if 0 < y 0 then 0 else 1 / 2) + y 1 / (8 * y 0)

/-- The branch of the angle valid on `|y₀| ≤ |y₁|`. -/
def angleB (y : Plane) : ℝ := (if 0 < y 1 then 1 / 4 else 3 / 4) - y 0 / (8 * y 1)

theorem phaseAngle_eq (y : Plane) :
    phaseAngle y = if |y 1| ≤ |y 0| then angleA y else angleB y := rfl

theorem eventually_pos_iff (i : Fin 2) {y : Plane} (h : y i ≠ 0) :
    ∀ᶠ z in nhds y, (0 < z i ↔ 0 < y i) := by
  have hc : Continuous fun z : Plane => z i := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
  rcases lt_or_gt_of_ne h with hn | hp
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with z hz
    exact ⟨fun h' => absurd h' (not_lt.2 hz.le), fun h' => absurd h' (not_lt.2 hn.le)⟩
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    exact ⟨fun _ => hp, fun _ => hz⟩

theorem hasFDerivAt_angleA {y : Plane} (h : y 0 ≠ 0) :
    HasFDerivAt angleA ((8 * y 0 ^ 2)⁻¹ • cross y : Plane →L[ℝ] ℝ) y := by
  have h1 := ((hasFDerivAt_ratio 0 1 h).const_mul (1 / 8 : ℝ)).const_add
    (if 0 < y 0 then (0 : ℝ) else 1 / 2)
  have hev : angleA =ᶠ[nhds y]
      fun z : Plane => (if 0 < y 0 then (0 : ℝ) else 1 / 2) + 1 / 8 * (z 1 / z 0) := by
    filter_upwards [eventually_pos_iff 0 h] with z hz
    simp only [angleA, if_congr hz rfl rfl]
    ring
  refine (h1.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext z
  simp [cross]
  field_simp

theorem hasFDerivAt_angleB {y : Plane} (h : y 1 ≠ 0) :
    HasFDerivAt angleB ((8 * y 1 ^ 2)⁻¹ • cross y : Plane →L[ℝ] ℝ) y := by
  have h1 := ((hasFDerivAt_ratio 1 0 h).const_mul (-(1 / 8) : ℝ)).const_add
    (if 0 < y 1 then (1 / 4 : ℝ) else 3 / 4)
  have hev : angleB =ᶠ[nhds y]
      fun z : Plane => (if 0 < y 1 then (1 / 4 : ℝ) else 3 / 4) + -(1 / 8) * (z 0 / z 1) := by
    filter_upwards [eventually_pos_iff 1 h] with z hz
    simp only [angleB, if_congr hz rfl rfl]
    ring
  refine (h1.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext z
  simp [cross]
  field_simp
  ring


/-! ## The phase is `C¹` off the origin -/

/-- The derivative of the phase: `DE(y) h = (iπ/4) E(y) (y × h) / R(y)²`. -/
def phaseDeriv (y : Plane) : Plane →L[ℝ] ℂ :=
  (cross y).smulRight ((Real.pi : ℂ) / 4 * Complex.I * phase y / ((sup y ^ 2 : ℝ) : ℂ))

theorem phaseDeriv_apply (y h : Plane) :
    phaseDeriv y h = ((y 0 * h 1 - y 1 * h 0 : ℝ) : ℂ) *
      ((Real.pi : ℂ) / 4 * Complex.I * phase y / ((sup y ^ 2 : ℝ) : ℂ)) := by
  simp [phaseDeriv, cross_apply]

theorem sup_eq_left {y : Plane} (h : |y 1| ≤ |y 0|) : sup y = |y 0| := max_eq_left h

theorem sup_eq_right {y : Plane} (h : |y 0| ≤ |y 1|) : sup y = |y 1| := max_eq_right h

theorem exp_angle_diag {y : Plane} (h0 : y 0 ≠ 0) (h : |y 0| = |y 1|) :
    Complex.exp (2 * Real.pi * Complex.I * (angleA y : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (angleB y : ℂ)) := by
  have h1 : y 1 ≠ 0 := fun h' => h0 (abs_eq_zero.1 (by rw [h, h', abs_zero]))
  rw [Complex.exp_eq_exp_iff_exists_int]
  have key : (∃ n : ℤ, angleA y = angleB y + n) := by
    rcases abs_eq_abs.1 h with e | e
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · have hn1 : y 1 < 0 := e ▸ hn
        refine ⟨0, ?_⟩
        unfold angleA angleB
        rw [if_neg (not_lt.2 hn.le), if_neg (not_lt.2 hn1.le), ← e]
        field_simp
        norm_num
      · have hp1 : 0 < y 1 := e ▸ hp
        refine ⟨0, ?_⟩
        unfold angleA angleB
        rw [if_pos hp, if_pos hp1, ← e]
        field_simp
        norm_num
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · have hp1 : 0 < y 1 := by linarith
        refine ⟨0, ?_⟩
        unfold angleA angleB
        rw [if_neg (not_lt.2 hn.le), if_pos hp1, e]
        field_simp
        norm_num
      · have hn1 : y 1 < 0 := by linarith
        refine ⟨-1, ?_⟩
        unfold angleA angleB
        rw [if_pos hp, if_neg (not_lt.2 hn1.le), e]
        field_simp
        norm_num
  obtain ⟨n, hn⟩ := key
  refine ⟨n, ?_⟩
  have : (angleA y : ℂ) = (angleB y : ℂ) + n := by exact_mod_cast hn
  rw [this]
  ring

theorem phase_eq_A {y : Plane} (h : |y 1| ≤ |y 0|) :
    phase y = Complex.exp (2 * Real.pi * Complex.I * (angleA y : ℂ)) := by
  simp [phase, phaseAngle_eq, h]

theorem phase_eq_B {y : Plane} (h1 : y 1 ≠ 0) (h : |y 0| ≤ |y 1|) :
    phase y = Complex.exp (2 * Real.pi * Complex.I * (angleB y : ℂ)) := by
  by_cases hd : |y 1| ≤ |y 0|
  · have e : |y 0| = |y 1| := le_antisymm h hd
    have h0 : y 0 ≠ 0 := fun h' => h1 (abs_eq_zero.1 (by rw [← e, h', abs_zero]))
    rw [phase_eq_A hd]
    exact exp_angle_diag h0 e
  · simp [phase, phaseAngle_eq, hd]

theorem hasFDerivAt_phaseA {y : Plane} (h0 : y 0 ≠ 0) (h : |y 1| ≤ |y 0|) :
    HasFDerivAt (fun z => Complex.exp (2 * Real.pi * Complex.I * (angleA z : ℂ)))
      (phaseDeriv y) y := by
  refine (hasFDerivAt_cexp_angle (hasFDerivAt_angleA h0)).congr_fderiv ?_
  have hs : sup y = |y 0| := sup_eq_left h
  have hp : phase y = Complex.exp (2 * Real.pi * Complex.I * (angleA y : ℂ)) := phase_eq_A h
  ext z
  simp only [phaseDeriv, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, hs, hp, sq_abs, Complex.real_smul]
  have : (y 0 : ℂ) ≠ 0 := by exact_mod_cast h0
  push_cast
  field_simp
  ring

theorem hasFDerivAt_phaseB {y : Plane} (h1 : y 1 ≠ 0) (h : |y 0| ≤ |y 1|) :
    HasFDerivAt (fun z => Complex.exp (2 * Real.pi * Complex.I * (angleB z : ℂ)))
      (phaseDeriv y) y := by
  refine (hasFDerivAt_cexp_angle (hasFDerivAt_angleB h1)).congr_fderiv ?_
  have hs : sup y = |y 1| := sup_eq_right h
  have hp : phase y = Complex.exp (2 * Real.pi * Complex.I * (angleB y : ℂ)) := phase_eq_B h1 h
  ext z
  simp only [phaseDeriv, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, hs, hp, sq_abs, Complex.real_smul]
  have : (y 1 : ℂ) ≠ 0 := by exact_mod_cast h1
  push_cast
  field_simp
  ring

/-- **Fact 1.** The phase is differentiable off the origin, with the derivative `phaseDeriv`. -/
theorem hasFDerivAt_phase {y : Plane} (hy : y ≠ 0) : HasFDerivAt phase (phaseDeriv y) y := by
  have hc0 : Continuous fun z : Plane => |z 0| :=
    continuous_abs.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun z : Plane => |z 1| :=
    continuous_abs.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous
  rcases lt_trichotomy |y 1| |y 0| with hlt | heq | hgt
  · have h0 : y 0 ≠ 0 := fun h' => by simp [h'] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
    refine (hasFDerivAt_phaseA h0 hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [(hc1.continuousAt).eventually_lt hc0.continuousAt hlt] with z hz
    exact phase_eq_A hz.le
  · have h0 : y 0 ≠ 0 := fun h' => hy (by
      have h1 : y 1 = 0 := abs_eq_zero.1 (by rw [heq, h', abs_zero])
      ext i; fin_cases i <;> simp [h', h1])
    have h1 : y 1 ≠ 0 := fun h' => h0 (abs_eq_zero.1 (by rw [← heq, h', abs_zero]))
    set s : Set Plane := {z | |z 1| ≤ |z 0|}
    set t : Set Plane := {z | |z 0| ≤ |z 1| ∧ z 1 ≠ 0}
    have hs : HasFDerivWithinAt phase (phaseDeriv y) s y :=
      ((hasFDerivAt_phaseA h0 heq.le).hasFDerivWithinAt).congr (fun z hz => phase_eq_A hz)
        (phase_eq_A heq.le)
    have ht : HasFDerivWithinAt phase (phaseDeriv y) t y :=
      ((hasFDerivAt_phaseB h1 heq.ge).hasFDerivWithinAt).congr (fun z hz => phase_eq_B hz.2 hz.1)
        (phase_eq_B h1 heq.ge)
    have hu : s ∪ t = univ := by
      ext z
      simp only [mem_union, mem_univ, iff_true, s, t, mem_setOf_eq]
      by_cases hz : |z 1| ≤ |z 0|
      · exact Or.inl hz
      · refine Or.inr ⟨(not_le.1 hz).le, fun h' => hz (by simp [h'])⟩
    have := hs.union ht
    rw [hu, hasFDerivWithinAt_univ] at this
    exact this
  · have h1 : y 1 ≠ 0 := fun h' => by simp [h'] at hgt; exact absurd hgt (not_lt.2 (abs_nonneg _))
    refine (hasFDerivAt_phaseB h1 hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [(hc0.continuousAt).eventually_lt hc1.continuousAt hgt] with z hz
    have hz1 : z 1 ≠ 0 := fun h' => by simp [h'] at hz; exact absurd hz (not_lt.2 (abs_nonneg _))
    exact phase_eq_B hz1 hz.le

/-! ## Basic facts on `sup`, `phase`, `squareField` -/

theorem norm_phase (y : Plane) : ‖phase y‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (phaseAngle y : ℂ)) = ((2 * Real.pi * phaseAngle y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [phase, this, Complex.norm_exp_ofReal_mul_I]

theorem norm_le_two_sup (y : Plane) : ‖y‖ ≤ 2 * sup y := by
  rw [EuclideanSpace.norm_eq]
  have h0 := abs_le_sup_zero y
  have h1 := abs_le_sup_one y
  have hs := sup_nonneg y
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), sq_abs (y 0), sq_abs (y 1)]

theorem squareField_of_lt {σ ℓ : ℝ} {y : Plane} (h : sup y < ℓ / 2) :
    squareField σ ℓ y = if |y 1| < |y 0| then vec 0 (σ * (2 * y 0)) else vec (σ * (-(2 * y 1))) 0 := by
  simp [squareField, sup] at *
  simp [h]

/-! ## Phase speed -/


theorem mul_abs_le {a p δ : ℝ} (hp : |p| ≤ δ) : |a * p| ≤ |a| * δ := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

/-- `|b|` is close to `|a|` when `|b - q| ≥ |a - p|`. -/
theorem key_real (a b p q δ R : ℝ) (hp : |p| ≤ δ) (hq : |q| ≤ δ) (hR : R = max |a| |b|)
    (h4 : 4 * δ ≤ R) :
    |(if |b - q| < |a - p| then a * (a - p) else b * (b - q)) - R ^ 2| ≤ 5 * δ * R := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hp
  have hap := mul_abs_le (a := a) hp
  have hbq := mul_abs_le (a := b) hq
  have e1 : |a - p| ≥ |a| - δ := by have := abs_sub_abs_le_abs_sub a p; linarith
  have e2 : |a - p| ≤ |a| + δ := by have := abs_sub a p; linarith
  have e3 : |b - q| ≥ |b| - δ := by have := abs_sub_abs_le_abs_sub b q; linarith
  have e4 : |b - q| ≤ |b| + δ := by have := abs_sub b q; linarith
  have hRa : |a| ≤ R := hR ▸ le_max_left _ _
  have hRb : |b| ≤ R := hR ▸ le_max_right _ _
  have sa : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have sb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  rw [abs_le] at hap hbq
  rcases le_total |b| |a| with hba | hab
  · have hRe : R = |a| := by rw [hR]; exact max_eq_left hba
    split_ifs with hc
    · rw [abs_le]; constructor <;> nlinarith
    · rw [not_lt] at hc
      have hb2 : |a| - 2 * δ ≤ |b| := by linarith
      have hb3 : (|a| - 2 * δ) ^ 2 ≤ |b| ^ 2 :=
        pow_le_pow_left₀ (by linarith) hb2 2
      have hb4 : |b| ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ b0 hba 2
      rw [abs_le]; constructor <;> nlinarith
  · have hRe : R = |b| := by rw [hR]; exact max_eq_right hab
    split_ifs with hc
    · have ha2 : |b| - 2 * δ ≤ |a| := by linarith
      have ha3 : (|b| - 2 * δ) ^ 2 ≤ |a| ^ 2 :=
        pow_le_pow_left₀ (by linarith) ha2 2
      have ha4 : |a| ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ a0 hab 2
      rw [abs_le]; constructor <;> nlinarith
    · rw [not_lt] at hc
      rw [abs_le]; constructor <;> nlinarith

/-- **Fact 2.** The phase turns at speed `iπσ/2` along the field of the turn, up to an error
`3π δ / r` when the field is evaluated at distance `< δ` from the point. -/
theorem phase_speed {σ ℓ δ r : ℝ} (hσ : |σ| = 1) {y z : Plane} (hr : 0 < r) (hyr : r ≤ sup y)
    (hδ : 4 * δ ≤ r) (hy : sup y ≤ ℓ / 2 - δ) (hz : ‖z‖ < δ) :
    ‖phaseDeriv y (squareField σ ℓ (y - z)) - ((Real.pi * σ / 2 : ℝ) * Complex.I) * phase y‖ ≤
      3 * Real.pi * δ / r := by
  have hδ0 : 0 < δ := (norm_nonneg z).trans_lt hz
  have hR : 0 < sup y := hr.trans_le hyr
  have hsup : sup (y - z) < ℓ / 2 := by
    have := sup_sub_le y z
    linarith
  have hp : |z 0| ≤ δ := ((abs_apply_le_norm z 0).trans hz.le)
  have hq : |z 1| ≤ δ := ((abs_apply_le_norm z 1).trans hz.le)
  have hk := key_real (y 0) (y 1) (z 0) (z 1) δ (sup y) hp hq rfl (hδ.trans hyr)
  -- the cross product of `y` with the field
  have hc : cross y (squareField σ ℓ (y - z)) - 2 * σ * sup y ^ 2 =
      2 * σ * ((if |y 1 - z 1| < |y 0 - z 0| then y 0 * (y 0 - z 0) else y 1 * (y 1 - z 1)) -
        sup y ^ 2) := by
    rw [squareField_of_lt hsup, cross_apply]
    simp only [PiLp.sub_apply]
    split_ifs with h <;> simp [vec] <;> ring
  have hcb : |cross y (squareField σ ℓ (y - z)) - 2 * σ * sup y ^ 2| ≤ 10 * δ * sup y := by
    rw [hc, abs_mul, abs_mul, hσ, abs_two]
    nlinarith [abs_nonneg ((if |y 1 - z 1| < |y 0 - z 0| then y 0 * (y 0 - z 0)
      else y 1 * (y 1 - z 1)) - sup y ^ 2)]
  set c := cross y (squareField σ ℓ (y - z)) with hcdef
  have e : phaseDeriv y (squareField σ ℓ (y - z)) - ((Real.pi * σ / 2 : ℝ) * Complex.I) * phase y =
      (((c - 2 * σ * sup y ^ 2) / sup y ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) / 4 * Complex.I * phase y) := by
    have hs0 : ((sup y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    simp only [phaseDeriv, ContinuousLinearMap.smulRight_apply, hcdef, Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_mul _ (phase y), norm_phase, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (pow_pos hR 2)]
  have hn : ‖(Real.pi : ℂ) / 4 * Complex.I‖ = Real.pi / 4 := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  rw [hn, mul_one, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hR 2) hr]
  have hπ := Real.pi_pos
  have h1 : |c - 2 * σ * sup y ^ 2| * (Real.pi / 4) * r ≤ 10 * δ * sup y * (Real.pi / 4) * sup y := by
    have := mul_le_mul_of_nonneg_right hcb (by positivity : 0 ≤ Real.pi / 4)
    calc |c - 2 * σ * sup y ^ 2| * (Real.pi / 4) * r ≤ |c - 2 * σ * sup y ^ 2| * (Real.pi / 4) * sup y :=
          mul_le_mul_of_nonneg_left hyr (by positivity)
      _ ≤ 10 * δ * sup y * (Real.pi / 4) * sup y :=
          mul_le_mul_of_nonneg_right this hR.le
  nlinarith [mul_pos hπ hδ0, mul_pos (mul_pos hπ hδ0) (pow_pos hR 2)]

/-! ## Homogeneity and equivariance -/

theorem smul_apply_zero (t : ℝ) (y : Plane) : (t • y) 0 = t * y 0 := by simp
theorem smul_apply_one (t : ℝ) (y : Plane) : (t • y) 1 = t * y 1 := by simp

theorem sup_smul {t : ℝ} (ht : 0 < t) (y : Plane) : sup (t • y) = t * sup y := by
  simp only [sup, smul_apply_zero, smul_apply_one, abs_mul, abs_of_pos ht]
  rw [mul_max_of_nonneg _ _ ht.le]

theorem phaseAngle_smul {t : ℝ} (ht : 0 < t) (y : Plane) : phaseAngle (t • y) = phaseAngle y := by
  simp only [phaseAngle, smul_apply_zero, smul_apply_one, abs_mul, abs_of_pos ht,
    mul_le_mul_iff_right₀ ht, mul_pos_iff_of_pos_left ht]
  have : t ≠ 0 := ht.ne'
  split_ifs <;> field_simp

theorem phase_smul {t : ℝ} (ht : 0 < t) (y : Plane) : phase (t • y) = phase y := by
  simp only [phase, phaseAngle_smul ht]

theorem exp_angle_eq {a b σ : ℝ} (n : ℤ) (h : a = b + σ / 4 + n) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
      Complex.exp (Real.pi * σ / 2 * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  have : (a : ℂ) = b + σ / 4 + n := by exact_mod_cast h
  rw [this]
  push_cast
  ring

theorem sup_rot {σ : ℝ} (hσ : |σ| = 1) (y : Plane) : sup (rot σ y) = sup y := by
  simp only [sup, rot, vec]
  simp [abs_mul, hσ, max_comm]

theorem phase_rot {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : Plane} (hy : y ≠ 0) :
    phase (rot σ y) = Complex.exp (Real.pi * σ / 2 * Complex.I) * phase y := by
  have hrot0 : (rot σ y) 0 = -(σ * y 1) := by simp [rot, vec]
  have hrot1 : (rot σ y) 1 = σ * y 0 := by simp [rot, vec]
  have habs0 : |(rot σ y) 0| = |y 1| := by
    rw [hrot0, abs_neg, abs_mul]; rcases hσ with rfl | rfl <;> simp
  have habs1 : |(rot σ y) 1| = |y 0| := by
    rw [hrot1, abs_mul]; rcases hσ with rfl | rfl <;> simp
  by_cases hc : |y 1| ≤ |y 0|
  · have h0 : y 0 ≠ 0 := fun h' => hy (by
      have h1 : y 1 = 0 := abs_eq_zero.1 (le_antisymm (by simpa [h'] using hc) (abs_nonneg _))
      ext i; fin_cases i <;> simp [h', h1])
    have h1' : (rot σ y) 1 ≠ 0 := by rw [hrot1]; rcases hσ with rfl | rfl <;> simpa using h0
    rw [phase_eq_B h1' (by rw [habs0, habs1]; exact hc), phase_eq_A hc]
    rcases hσ with rfl | rfl
    · refine exp_angle_eq (σ := 1) 0 ?_
      rcases lt_or_gt_of_ne h0 with hn | hp
      · have hn' : ¬ 0 < y 0 := not_lt.2 hn.le
        simp only [angleA, angleB, hrot0, hrot1, one_mul, neg_neg, hn', hn, if_false, if_true]
        field_simp <;> ring
      · simp only [angleA, angleB, hrot0, hrot1, one_mul, neg_neg, hp, if_true]
        field_simp <;> ring
    · refine exp_angle_eq (σ := -1) (if 0 < y 0 then 1 else 0) ?_
      rcases lt_or_gt_of_ne h0 with hn | hp
      · have hn' : ¬ 0 < y 0 := not_lt.2 hn.le
        simp only [angleA, angleB, hrot0, hrot1, neg_mul, one_mul, neg_neg, neg_pos, hn', hn,
          if_false, if_true]
        field_simp <;> ring
      · have hp' : ¬ y 0 < 0 := not_lt.2 hp.le
        simp only [angleA, angleB, hrot0, hrot1, neg_mul, one_mul, neg_neg, neg_pos, hp', hp,
          if_false, if_true]
        field_simp <;> ring
  · rw [not_le] at hc
    have h1 : y 1 ≠ 0 := fun h' => by simp [h'] at hc; exact absurd hc (not_lt.2 (abs_nonneg _))
    rw [phase_eq_A (by rw [habs0, habs1]; exact hc.le), phase_eq_B h1 hc.le]
    rcases hσ with rfl | rfl
    · refine exp_angle_eq (σ := 1) (if 0 < y 1 then 0 else -1) ?_
      rcases lt_or_gt_of_ne h1 with hn | hp
      · have hn' : ¬ 0 < y 1 := not_lt.2 hn.le
        simp only [angleA, angleB, hrot0, hrot1, one_mul, neg_neg, neg_pos, hn', hn, if_false,
          if_true]
        field_simp <;> ring
      · have hp' : ¬ y 1 < 0 := not_lt.2 hp.le
        simp only [angleA, angleB, hrot0, hrot1, one_mul, neg_neg, neg_pos, hp', hp, if_false,
          if_true]
        field_simp <;> ring
    · refine exp_angle_eq (σ := -1) 0 ?_
      rcases lt_or_gt_of_ne h1 with hn | hp
      · have hn' : ¬ 0 < y 1 := not_lt.2 hn.le
        simp only [angleA, angleB, hrot0, hrot1, neg_mul, one_mul, neg_neg, hn', hn, if_false,
          if_true]
        field_simp <;> ring
      · simp only [angleA, angleB, hrot0, hrot1, neg_mul, one_mul, neg_neg, hp, if_false,
          if_true]
        field_simp <;> ring

/-! ## Reconstruction of a point from its action and its phase

The normalized arc length parametrization `θ ↦ (squareP θ, squareP (θ - 1/4))` of the boundary of
`[-1, 1]²` is `16`-Lipschitz in the `ℓ¹` norm and `1`-periodic, and inverts the phase. -/

/-- The clamp to `[-1, 1]`. -/
def clampOne (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- The distance to the nearest integer. -/
def wave (θ : ℝ) : ℝ := |θ - round θ|

/-- The first coordinate of the normalized arc length parametrization of `∂[-1,1]²`. -/
def squareP (θ : ℝ) : ℝ := clampOne (2 - 8 * wave θ)

theorem clampOne_of_one_le {u : ℝ} (h : 1 ≤ u) : clampOne u = 1 := by
  simp [clampOne, min_eq_left h]

theorem clampOne_of_le_neg_one {u : ℝ} (h : u ≤ -1) : clampOne u = -1 := by
  have : min 1 u = u := min_eq_right (by linarith)
  simp [clampOne, this, h]

theorem clampOne_of_abs_le {u : ℝ} (h : |u| ≤ 1) : clampOne u = u := by
  rw [abs_le] at h
  simp [clampOne, min_eq_right h.2, max_eq_right h.1]

theorem abs_clampOne_sub_le (a b : ℝ) : |clampOne a - clampOne b| ≤ |a - b| := by
  unfold clampOne
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  refine max_le (by simp) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  exact max_le (by simp) le_rfl

theorem abs_wave_sub_le (a b : ℝ) : |wave a - wave b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, wave a ≤ wave b + |a - b| := by
    intro a b
    have h1 : wave a ≤ |a - round b| := round_le a (round b)
    have h2 : |a - round b| ≤ |a - b| + |b - round b| := by
      have := abs_add_le (a - b) (b - round b)
      simpa using this
    unfold wave at h1 ⊢; linarith
  rw [abs_le]
  have := key a b
  have := key b a
  rw [abs_sub_comm b a] at this
  constructor <;> linarith

theorem wave_add_int (θ : ℝ) (m : ℤ) : wave (θ + m) = wave θ := by
  simp only [wave, round_add_intCast]
  congr 1; push_cast; ring

theorem wave_eq {θ : ℝ} (n : ℤ) (h : |θ - n| ≤ 1 / 2) : wave θ = |θ - n| := by
  refine le_antisymm (round_le θ n) ?_
  by_cases hn : round θ = n
  · simp [wave, hn]
  · have h3 : (1 : ℝ) ≤ |(round θ : ℝ) - n| := by
      have : (round θ : ℤ) ≠ n := hn
      have : (1 : ℤ) ≤ |round θ - n| := Int.one_le_abs (sub_ne_zero.2 this)
      exact_mod_cast this
    have h4 : |(round θ : ℝ) - n| ≤ |θ - round θ| + |θ - n| := by
      have := abs_sub_le (round θ : ℝ) θ n
      rwa [abs_sub_comm (round θ : ℝ) θ] at this
    unfold wave; linarith

theorem wave_ge {θ : ℝ} (h1 : 3 / 8 ≤ θ) (h2 : θ ≤ 5 / 8) : 3 / 8 ≤ wave θ := by
  unfold wave
  rcases le_or_gt (round θ) 0 with h | h
  · have : (round θ : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ round θ := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

theorem abs_squareP_sub_le (a b : ℝ) : |squareP a - squareP b| ≤ 8 * |a - b| := by
  unfold squareP
  refine (abs_clampOne_sub_le _ _).trans ?_
  have := abs_wave_sub_le a b
  have e : (2 - 8 * wave a) - (2 - 8 * wave b) = -(8 * (wave a - wave b)) := by ring
  rw [e, abs_neg, abs_mul]
  norm_num
  linarith

theorem squareP_add_int (θ : ℝ) (m : ℤ) : squareP (θ + m) = squareP θ := by
  simp [squareP, wave_add_int]

theorem two_mul_abs_le_norm_exp (β : ℝ) (h : |β| ≤ 1 / 2) :
    4 * |β| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ := by
  have e : (2 * Real.pi * Complex.I * (β : ℂ)) = Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hπ := Real.pi_pos
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  have e2 : 2 * Real.pi * β / 2 = Real.pi * β := by ring
  rw [e2]
  have : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
    rcases le_total 0 β with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [(abs_le.1 h).2])
    · rw [abs_of_nonpos hb]
      have : Real.pi * -β = -(Real.pi * β) := by ring
      rw [this, Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [(abs_le.1 h).1])
  rw [this]
  have h2 := Real.mul_le_sin (x := Real.pi * |β|) (by positivity) (by nlinarith [abs_nonneg β])
  have e3 : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp
  rw [e3] at h2
  linarith

theorem wave_zero_eq {θ : ℝ} (h : |θ| ≤ 1 / 2) : wave θ = |θ| := by
  simpa using wave_eq 0 (by simpa using h)

theorem squareP_A_pos {u : ℝ} (hu : |u| ≤ 1) :
    squareP (u / 8) = 1 ∧ squareP (u / 8 - 1 / 4) = u := by
  rw [abs_le] at hu
  constructor
  · unfold squareP
    have h1 : |u / 8| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [wave_zero_eq h1]
    have h2 : |u / 8| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    exact clampOne_of_one_le (by linarith)
  · unfold squareP
    have h1 : |u / 8 - 1 / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [wave_zero_eq h1, abs_of_nonpos (by linarith)]
    rw [clampOne_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

theorem squareP_A_neg {u : ℝ} (hu : |u| ≤ 1) :
    squareP (1 / 2 + u / 8) = -1 ∧ squareP (1 / 2 + u / 8 - 1 / 4) = -u := by
  rw [abs_le] at hu
  constructor
  · unfold squareP
    have := wave_ge (θ := 1 / 2 + u / 8) (by linarith) (by linarith)
    exact clampOne_of_le_neg_one (by linarith)
  · unfold squareP
    have h1 : |1 / 2 + u / 8 - 1 / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [wave_zero_eq h1, abs_of_nonneg (by linarith)]
    rw [clampOne_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

theorem squareP_B_pos {v : ℝ} (hv : |v| ≤ 1) :
    squareP (1 / 4 - v / 8) = v ∧ squareP (1 / 4 - v / 8 - 1 / 4) = 1 := by
  rw [abs_le] at hv
  constructor
  · unfold squareP
    have h1 : |1 / 4 - v / 8| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [wave_zero_eq h1, abs_of_nonneg (by linarith)]
    rw [clampOne_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · unfold squareP
    have h1 : |1 / 4 - v / 8 - 1 / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [wave_zero_eq h1]
    have h2 : |1 / 4 - v / 8 - 1 / 4| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    exact clampOne_of_one_le (by linarith)

theorem squareP_B_neg {v : ℝ} (hv : |v| ≤ 1) :
    squareP (3 / 4 - v / 8) = -v ∧ squareP (3 / 4 - v / 8 - 1 / 4) = -1 := by
  rw [abs_le] at hv
  constructor
  · unfold squareP
    have h1 : |3 / 4 - v / 8 - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have := wave_eq 1 (θ := 3 / 4 - v / 8) (by simpa using h1)
    rw [this]
    rw [Int.cast_one, abs_of_nonpos (by linarith)]
    rw [clampOne_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · unfold squareP
    have := wave_ge (θ := 3 / 4 - v / 8 - 1 / 4) (by linarith) (by linarith)
    exact clampOne_of_le_neg_one (by linarith)

theorem abs_ratio_le_one {a b : ℝ} (h : |b| ≤ |a|) (ha : a ≠ 0) : |b / a| ≤ 1 := by
  rw [abs_div, div_le_one (abs_pos.2 ha)]; exact h

theorem coord_eq {y : Plane} (hy : y ≠ 0) :
    y 0 = sup y * squareP (phaseAngle y) ∧ y 1 = sup y * squareP (phaseAngle y - 1 / 4) := by
  by_cases hc : |y 1| ≤ |y 0|
  · have h0 : y 0 ≠ 0 := fun h' => hy (by
      have h1 : y 1 = 0 := abs_eq_zero.1 (le_antisymm (by simpa [h'] using hc) (abs_nonneg _))
      ext i; fin_cases i <;> simp [h', h1])
    have hu := abs_ratio_le_one hc h0
    have hs := sup_eq_left hc
    have e : phaseAngle y = (if 0 < y 0 then 0 else 1 / 2) + y 1 / (8 * y 0) := by
      simp [phaseAngle, hc]
    have e8 : y 1 / (8 * y 0) = (y 1 / y 0) / 8 := by field_simp
    rw [hs, e, e8]
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have hn' : ¬ 0 < y 0 := not_lt.2 hn.le
      obtain ⟨h1, h2⟩ := squareP_A_neg hu
      simp only [hn', if_false]
      rw [h1, h2, abs_of_neg hn]
      constructor <;> field_simp
    · obtain ⟨h1, h2⟩ := squareP_A_pos hu
      simp only [hp, if_true, zero_add]
      rw [h1, h2, abs_of_pos hp]
      constructor <;> field_simp
  · rw [not_le] at hc
    have h1 : y 1 ≠ 0 := fun h' => by simp [h'] at hc; exact absurd hc (not_lt.2 (abs_nonneg _))
    have hv := abs_ratio_le_one hc.le h1
    have hs := sup_eq_right hc.le
    have e : phaseAngle y = (if 0 < y 1 then 1 / 4 else 3 / 4) - y 0 / (8 * y 1) := by
      simp [phaseAngle, not_le.2 hc]
    have e8 : y 0 / (8 * y 1) = (y 0 / y 1) / 8 := by field_simp
    rw [hs, e, e8]
    rcases lt_or_gt_of_ne h1 with hn | hp
    · have hn' : ¬ 0 < y 1 := not_lt.2 hn.le
      obtain ⟨h1', h2⟩ := squareP_B_neg hv
      simp only [hn', if_false]
      rw [h1', h2, abs_of_neg hn]
      constructor <;> field_simp
    · obtain ⟨h1', h2⟩ := squareP_B_pos hv
      simp only [hp, if_true]
      rw [h1', h2, abs_of_pos hp]
      constructor <;> field_simp

theorem norm_le_abs_add (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

/-- Two points of the same square `{R = ρ}` are at distance at most `4 ρ |E y - E y'|`. -/
theorem norm_sub_le_of_sup_eq {y y' : Plane} (hy : y ≠ 0) (hy' : y' ≠ 0) (hs : sup y = sup y') :
    ‖y - y'‖ ≤ 4 * sup y * ‖phase y - phase y'‖ := by
  obtain ⟨c0, c1⟩ := coord_eq hy
  obtain ⟨c0', c1'⟩ := coord_eq hy'
  rw [← hs] at c0' c1'
  set Θ := phaseAngle y
  set Θ' := phaseAngle y'
  set m : ℤ := round (Θ - Θ')
  set β : ℝ := Θ - Θ' - m with hβ
  have hβ1 : |β| ≤ 1 / 2 := abs_sub_round (Θ - Θ')
  have hρ := sup_pos hy
  -- the phases
  have hph : 4 * |β| ≤ ‖phase y - phase y'‖ := by
    have e : phase y - phase y' = Complex.exp (2 * Real.pi * Complex.I * (Θ' : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1) := by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (Θ : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (Θ' : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-m, ?_⟩
        have : (β : ℂ) = Θ - Θ' - m := by rw [hβ]; push_cast; ring
        rw [this]; push_cast; ring
      have hne := Complex.exp_ne_zero (2 * Real.pi * Complex.I * (Θ' : ℂ))
      rw [h1]
      show Complex.exp _ - Complex.exp _ = _
      field_simp
      rfl
    rw [e, norm_mul]
    have : ‖Complex.exp (2 * Real.pi * Complex.I * (Θ' : ℂ))‖ = 1 := norm_phase y'
    rw [this, one_mul]
    exact two_mul_abs_le_norm_exp β hβ1
  -- the coordinates
  have d0 : |y 0 - y' 0| ≤ sup y * (8 * |β|) := by
    rw [c0, c0', ← mul_sub, abs_mul, abs_of_pos hρ]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    have := abs_squareP_sub_le Θ (Θ' + m)
    rw [squareP_add_int] at this
    have e : Θ - (Θ' + m) = β := by rw [hβ]; ring
    rw [e] at this
    exact this
  have d1 : |y 1 - y' 1| ≤ sup y * (8 * |β|) := by
    rw [c1, c1', ← mul_sub, abs_mul, abs_of_pos hρ]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    have := abs_squareP_sub_le (Θ - 1 / 4) (Θ' - 1 / 4 + m)
    rw [squareP_add_int] at this
    have e : Θ - 1 / 4 - (Θ' - 1 / 4 + m) = β := by rw [hβ]; ring
    rw [e] at this
    exact this
  calc ‖y - y'‖ ≤ |(y - y') 0| + |(y - y') 1| := norm_le_abs_add _
    _ ≤ sup y * (8 * |β|) + sup y * (8 * |β|) := add_le_add d0 d1
    _ ≤ 4 * sup y * ‖phase y - phase y'‖ := by nlinarith

/-- **Fact 3.** The point is reconstructed from its action and its phase. -/
theorem norm_sub_le {y y' : Plane} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    ‖y - y'‖ ≤ 2 * |sup y - sup y'| + 4 * sup y * ‖phase y - phase y'‖ := by
  have hρ := sup_pos hy
  have hρ' := sup_pos hy'
  set t : ℝ := sup y / sup y' with ht
  have htp : 0 < t := div_pos hρ hρ'
  set y'' : Plane := t • y' with hy''
  have hs : sup y = sup y'' := by
    rw [hy'', sup_smul htp, ht]; field_simp
  have hne : y'' ≠ 0 := by
    intro h; have := sup_pos hy; rw [hs, h] at this
    simp [sup] at this
  have h1 := norm_sub_le_of_sup_eq hy hne hs
  rw [hy'', phase_smul htp] at h1
  have h2 : ‖y'' - y'‖ ≤ 2 * |sup y - sup y'| := by
    have : y'' - y' = (t - 1) • y' := by rw [hy'', sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    have e : t - 1 = (sup y - sup y') / sup y' := by rw [ht]; field_simp
    rw [e, abs_div, abs_of_pos hρ']
    have := norm_le_two_sup y'
    calc |sup y - sup y'| / sup y' * ‖y'‖ ≤ |sup y - sup y'| / sup y' * (2 * sup y') :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * |sup y - sup y'| := by field_simp
  calc ‖y - y'‖ = ‖(y - y'') + (y'' - y')‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y - y''‖ + ‖y'' - y'‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Superexponential.Ambrosio.Turn
