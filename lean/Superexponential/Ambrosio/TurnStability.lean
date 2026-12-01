import Superexponential.Ambrosio.TurnPhase
import Superexponential.Ambrosio.Shift
import Superexponential.TurnFieldTorus

/-!
# Stability of the turn under mollification (part C and the target)

The proof of `TurnStability` (Ambrosio's Theorem 6.6 for the field of a turn): the field of the
turn is `σ (-∂₁H, ∂₀H)` for the Hamiltonian `H = min (R, ℓ/2)²` with `R` the action, so that along
a flow of the mollified field `H` is nearly conserved (part B, `TurnHamiltonian.lean`, here the
hypothesis `HamiltonianConserved`). Away from the center and the boundary of the square the action
`R` is then nearly conserved and the phase `E` (part A, `TurnPhase.lean`) turns at the speed of the
quarter turn up to an error `O(δ/r)`, so that `(R, E)` reconstructs the position of the time-one
map up to `O(δ/r)`. The points near the center and near the boundary of the square have small area.
-/

noncomputable section
open Set MeasureTheory
namespace Superexponential.Ambrosio.Turn

/-! ## The mollified field -/

/-- The field `turnField ∘ project` on the plane. -/
abbrev uT (a₁ a₂ ℓ : ℝ) (ccw : Bool) : Plane → Plane := turnField a₁ a₂ ℓ ccw ∘ project

theorem uT_lattice (a₁ a₂ ℓ : ℝ) (ccw : Bool) (p : Plane) (k : Fin 2 → ℤ) :
    uT a₁ a₂ ℓ ccw (p + lattice k) = uT a₁ a₂ ℓ ccw p := by
  simp [uT, project_add_lattice]

theorem mollify_lattice (δ : ℝ) {u : Plane → Plane} (hu : ∀ p k, u (p + lattice k) = u p)
    (p : Plane) (k : Fin 2 → ℤ) : mollify δ u (p + lattice k) = mollify δ u p := by
  unfold mollify
  congr 1; funext z
  rw [show p + lattice k - z = (p - z) + lattice k by abel, hu]

theorem norm_lt_of_normed_ne {δ : ℝ} (hδ : 0 < δ) {z : Plane}
    (hz : (bump δ).normed volume z ≠ 0) : ‖z‖ < δ := by
  have hz' : z ∈ Function.support ((bump δ).normed volume) := hz
  rwa [ContDiffBump.support_normed_eq, bump_rOut hδ, Metric.mem_ball, dist_zero_right] at hz'

theorem norm_turnField_le (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 ≤ ℓ) (z : TwoTorus) :
    ‖turnField a₁ a₂ ℓ ccw z‖ ≤ ℓ := by
  rw [turnField_eq]; exact norm_uField_le ℓ _ hℓ (abs_sigma ccw) _

theorem integrable_normed_smul_uT (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 ≤ ℓ) (δ : ℝ) (p : Plane) :
    Integrable (fun z => (bump δ).normed volume z • uT a₁ a₂ ℓ ccw (p - z)) volume := by
  refine Integrable.mono' (g := fun z => ℓ * (bump δ).normed volume z)
    ((ContDiffBump.integrable_normed _).const_mul ℓ) ?_ ?_
  · refine (ContDiffBump.continuous_normed _).aestronglyMeasurable.smul ?_
    exact ((measurable_turnField a₁ a₂ ℓ ccw).comp
      (measurable_project.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_turnField_le a₁ a₂ ℓ ccw hℓ _)
      (ContDiffBump.nonneg_normed _ _)

theorem normed_smul_uT_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ : ℝ} (hδ : 0 < δ) (hℓ1 : ℓ ≤ 1)
    {w : Plane} (hw : sup w + δ ≤ ℓ / 2) (z : Plane) :
    (bump δ).normed volume z • uT a₁ a₂ ℓ ccw (liftCenter a₁ a₂ ℓ + w - z) =
      (bump δ).normed volume z • squareField (sgn ccw) ℓ (w - z) := by
  by_cases hz : (bump δ).normed volume z = 0
  · simp [hz]
  · congr 1
    have hzn := norm_lt_of_normed_ne hδ hz
    have hs : sup (w - z) < 1 / 2 := by
      have := sup_sub_le w z
      linarith
    simp only [uT, Function.comp]
    rw [show liftCenter a₁ a₂ ℓ + w - z = liftCenter a₁ a₂ ℓ + (w - z) by abel,
      turnField_project, rep_eq_self hs]

/-- The mollified field at `c̃ + w`, as the average of the field of the square. -/
theorem mollify_apply (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ : ℝ} (hδ : 0 < δ) (hℓ1 : ℓ ≤ 1) {w : Plane}
    (hw : sup w + δ ≤ ℓ / 2) :
    mollify δ (uT a₁ a₂ ℓ ccw) (liftCenter a₁ a₂ ℓ + w) =
      ∫ z, (bump δ).normed volume z • squareField (sgn ccw) ℓ (w - z) := by
  unfold mollify
  congr 1; funext z
  exact normed_smul_uT_eq a₁ a₂ ℓ ccw hδ hℓ1 hw z

theorem integrable_normed_smul_squareField (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ : ℝ} (hδ : 0 < δ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {w : Plane} (hw : sup w + δ ≤ ℓ / 2) :
    Integrable (fun z => (bump δ).normed volume z • squareField (sgn ccw) ℓ (w - z)) volume := by
  have := integrable_normed_smul_uT a₁ a₂ ℓ ccw hℓ δ (liftCenter a₁ a₂ ℓ + w)
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  exact normed_smul_uT_eq a₁ a₂ ℓ ccw hδ hℓ1 hw z

/-- **Mollified phase speed.** -/
theorem phaseDeriv_mollify_bound (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ r : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hr : 0 < r) (h4 : 4 * δ ≤ r) {w : Plane} (hyr : r ≤ sup w)
    (hy : sup w ≤ ℓ / 2 - δ) :
    ‖phaseDeriv w (mollify δ (uT a₁ a₂ ℓ ccw) (liftCenter a₁ a₂ ℓ + w)) -
      ((Real.pi * sgn ccw / 2 : ℝ) * Complex.I) * phase w‖ ≤ 3 * Real.pi * δ / r := by
  have hσ : |sgn ccw| = 1 := by cases ccw <;> simp [sgn]
  have hσ' : sgn ccw = 1 ∨ sgn ccw = -1 := by cases ccw <;> simp [sgn]
  rw [mollify_apply a₁ a₂ ℓ ccw hδ hℓ1 (by linarith)]
  set ρ := (bump δ).normed volume with hρ
  set κ : ℂ := ((Real.pi * sgn ccw / 2 : ℝ) * Complex.I) * phase w with hκ
  have hint := integrable_normed_smul_squareField a₁ a₂ ℓ ccw hδ hℓ.le hℓ1 (w := w) (by linarith)
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  have h1 : κ = ∫ z, ρ z • κ := by
    rw [integral_smul_const, hρ, ContDiffBump.integral_normed, one_smul]
  have hint2 : Integrable (fun z => (phaseDeriv w) (ρ z • squareField (sgn ccw) ℓ (w - z))) volume :=
    (phaseDeriv w).integrable_comp hint
  have hint3 : Integrable (fun z => ρ z • κ) volume :=
    (ContDiffBump.integrable_normed _).smul_const _
  rw [h1, ← integral_sub hint2 hint3]
  have hB : ∫ z, ρ z * (3 * Real.pi * δ / r) = 3 * Real.pi * δ / r := by
    rw [integral_mul_const, hρ, ContDiffBump.integral_normed, one_mul]
  rw [← hB]
  refine norm_integral_le_of_norm_le ((ContDiffBump.integrable_normed _).mul_const _) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : ρ z = 0
  · simp [hz]
  · have hzn := norm_lt_of_normed_ne hδ hz
    have hρ0 : 0 < ρ z := lt_of_le_of_ne (ContDiffBump.nonneg_normed _ _) (Ne.symm hz)
    simp only [map_smul]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left (phase_speed hσ hr hyr h4 hy hzn) hρ0.le

/-! ## Confinement and the trajectory in centered coordinates -/

theorem confine {ℓ δ r R ρ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hδ : 0 < δ) (hr : 0 < r)
    (hr8 : r ≤ 1 / 8) (hδr : δ ≤ r ^ 2 / 2) (hR1 : 2 * r ≤ R) (hR2 : R ≤ ℓ / 2 - δ - δ / r)
    (hρ : 0 ≤ ρ) (hH : |min ρ (ℓ / 2) ^ 2 - R ^ 2| ≤ 2 * ℓ * δ) :
    |ρ - R| ≤ δ / r ∧ r ≤ ρ ∧ ρ ≤ ℓ / 2 - δ := by
  have hδr' : δ / r ≤ r / 2 := by
    rw [div_le_iff₀ hr]; nlinarith
  have h8 : 8 * δ ≤ δ / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have hRl : R < ℓ / 2 := by linarith
  have hρl : ρ < ℓ / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [min_eq_right hcon, abs_le] at hH
    nlinarith [hH.2]
  rw [min_eq_left hρl.le] at hH
  have hsum : 2 * r ≤ ρ + R := by linarith
  have key : |ρ - R| * (2 * r) ≤ 2 * ℓ * δ := by
    have : |ρ ^ 2 - R ^ 2| = |ρ - R| * (ρ + R) := by
      rw [show ρ ^ 2 - R ^ 2 = (ρ - R) * (ρ + R) by ring, abs_mul, abs_of_nonneg (show 0 ≤ ρ + R by linarith)]
    calc |ρ - R| * (2 * r) ≤ |ρ - R| * (ρ + R) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |ρ ^ 2 - R ^ 2| := this.symm
      _ ≤ 2 * ℓ * δ := hH
  have hb : |ρ - R| ≤ δ / r := by
    rw [le_div_iff₀ hr]
    nlinarith [abs_nonneg (ρ - R)]
  refine ⟨hb, ?_, ?_⟩ <;> [skip; skip] <;> have := abs_le.1 hb <;> linarith

theorem continuous_sup : Continuous sup := by
  unfold sup
  exact ((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous).max
    (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous))

theorem sup_le_norm (y : Plane) : sup y ≤ ‖y‖ :=
  max_le (abs_apply_le_norm y 0) (abs_apply_le_norm y 1)

theorem continuous_project : Continuous project := by
  unfold project
  exact ((AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous).prodMk
    ((AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous)



/-! ## The good points -/

theorem hamiltonian_eq (a₁ a₂ ℓ : ℝ) (x : Plane) :
    hamiltonian a₁ a₂ ℓ x = min (dist (project x) (turnCenter a₁ a₂ ℓ)) (ℓ / 2) ^ 2 := rfl

/-- At a point of the unit cell at distance in `[2r, ℓ/2 - δ - δ/r]` from the center, the time-one
map of a flow of the mollified field is within `21 δ / r` of the turn. -/
theorem good_point (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hH : HamiltonianConserved a₁ a₂ ℓ ccw) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (hδr : δ ≤ r ^ 2 / 2) (h4 : 4 * δ ≤ r) {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (uT a₁ a₂ ℓ ccw)) φ) {x : Plane}
    (hx1 : 2 * r ≤ dist (project x) (turnCenter a₁ a₂ ℓ))
    (hx2 : dist (project x) (turnCenter a₁ a₂ ℓ) ≤ ℓ / 2 - δ - δ / r) :
    dist (project (φ 1 x)) ((Move.turn a₁ a₂ ℓ ccw).map (project x)) ≤ 21 * δ / r := by
  have hσ := sgn_cases ccw
  have hσ1 := abs_sgn ccw
  set cl := liftCenter a₁ a₂ ℓ with hcl
  set σ := sgn ccw with hσdef
  set ū := mollify δ (uT a₁ a₂ ℓ ccw) with hū
  set k := nearest (x - cl) with hk
  set yx := rep (x - cl) with hyx
  have hR₀ : sup yx = dist (project x) (turnCenter a₁ a₂ ℓ) := by
    rw [← dist_center a₁ a₂ ℓ (x - cl), add_sub_cancel]
  set R₀ := sup yx with hR₀def
  set f : ℝ → Plane := fun t => φ t x with hf
  set ŷ : ℝ → Plane := fun t => f t - cl - lattice k with hŷ
  have hf0 : f 0 = x := hφ.1 x
  have hŷ0 : ŷ 0 = yx := by
    simp only [hŷ, hf0, hyx, rep, hk]
  have hfŷ : ∀ t, f t = cl + ŷ t + lattice k := by
    intro t; simp only [hŷ]; abel
  have hper : ∀ t, ū (f t) = ū (cl + ŷ t) := by
    intro t
    rw [hfŷ t, hū]
    exact mollify_lattice δ (uT_lattice a₁ a₂ ℓ ccw) _ _
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ŷ (ū (cl + ŷ t)) (Icc 0 1) t := by
    intro t ht
    have := ((hφ.2 x t ht).sub_const cl).sub_const (lattice k)
    rw [← hper t]
    exact this
  have hcont : ContinuousOn ŷ (Icc 0 1) := fun t ht => (hderiv t ht).continuousWithinAt
  -- the dichotomy for the distance to the center
  have hρ : ∀ t, dist (project (f t)) (turnCenter a₁ a₂ ℓ) = sup (rep (ŷ t)) := by
    intro t
    rw [← dist_center a₁ a₂ ℓ (ŷ t), hfŷ t, project_add_lattice]
  -- conservation of the Hamiltonian
  have hconf : ∀ t ∈ Icc (0 : ℝ) 1,
      |dist (project (f t)) (turnCenter a₁ a₂ ℓ) - R₀| ≤ δ / r ∧
        r ≤ dist (project (f t)) (turnCenter a₁ a₂ ℓ) ∧
        dist (project (f t)) (turnCenter a₁ a₂ ℓ) ≤ ℓ / 2 - δ := by
    intro t ht
    have h := hH δ hδ φ hφ x t ht
    rw [hamiltonian_eq, hamiltonian_eq] at h
    have hRl : dist (project x) (turnCenter a₁ a₂ ℓ) ≤ ℓ / 2 := by
      have : 0 ≤ δ / r := by positivity
      linarith
    rw [min_eq_left hRl] at h
    rw [← hR₀] at h hx1 hx2
    exact confine hℓ hℓ1 hδ hr hr8 hδr hx1 hx2 dist_nonneg h
  -- the trajectory stays in `{sup < 1/2}`
  have hS : ContinuousOn (fun t => sup (ŷ t)) (Icc 0 1) := continuous_sup.comp_continuousOn hcont
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, sup (ŷ t) < 1 / 2 := by
    intro t ht
    by_contra hcon
    rw [not_lt] at hcon
    have hR0lt : R₀ < 1 / 2 - δ / 2 := by
      have : 0 ≤ δ / r := by positivity
      linarith
    have hmem : (1 / 2 - δ / 2 : ℝ) ∈ Icc (sup (ŷ 0)) (sup (ŷ t)) := by
      rw [hŷ0]; constructor <;> linarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1
      (hS.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hlt' : sup (ŷ s) < 1 / 2 := by simp only at hs'; linarith
    have := hρ s
    rw [rep_eq_self hlt'] at this
    have h3 := (hconf s hs1).2.2
    simp only at hs'
    linarith
  have hsupρ : ∀ t ∈ Icc (0 : ℝ) 1, sup (ŷ t) = dist (project (f t)) (turnCenter a₁ a₂ ℓ) := by
    intro t ht
    rw [hρ t, rep_eq_self (hlt t ht)]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ŷ t ≠ 0 := by
    intro t ht h0
    have := (hconf t ht).2.1
    rw [← hsupρ t ht, h0] at this
    simp [sup] at this
    linarith
  -- the phase
  set ζ : ℂ := Complex.exp (Real.pi * σ / 2 * Complex.I) with hζ
  set q : ℝ → ℂ := fun t => Complex.exp (((-(Real.pi * σ / 2) * t : ℝ) : ℂ) * Complex.I) with hq
  set g : ℝ → ℂ := fun t => phase (ŷ t) * q t with hg
  have hqderiv : ∀ t, HasDerivAt q (q t * (((-(Real.pi * σ / 2) : ℝ) : ℂ) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (-(Real.pi * σ / 2) * t : ℝ)) (-(Real.pi * σ / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(Real.pi * σ / 2))
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    simpa [hq, mul_comm] using h2
  have hgderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (phaseDeriv (ŷ t) (ū (cl + ŷ t)) * q t +
        phase (ŷ t) * (q t * (((-(Real.pi * σ / 2) : ℝ) : ℂ) * Complex.I))) (Icc 0 1) t := by
    intro t ht
    have h1 := (hasFDerivAt_phase (hne t ht)).comp_hasDerivWithinAt t (hderiv t ht)
    exact h1.mul (hqderiv t).hasDerivWithinAt
  have hgbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖phaseDeriv (ŷ t) (ū (cl + ŷ t)) * q t +
        phase (ŷ t) * (q t * (((-(Real.pi * σ / 2) : ℝ) : ℂ) * Complex.I))‖ ≤ 3 * Real.pi * δ / r := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hb := phaseDeriv_mollify_bound a₁ a₂ ℓ ccw hδ hℓ hℓ1 hr h4
      (w := ŷ t) (by rw [hsupρ t ht']; exact (hconf t ht').2.1)
      (by rw [hsupρ t ht']; exact (hconf t ht').2.2)
    have e : phaseDeriv (ŷ t) (ū (cl + ŷ t)) * q t +
        phase (ŷ t) * (q t * (((-(Real.pi * σ / 2) : ℝ) : ℂ) * Complex.I)) =
        (phaseDeriv (ŷ t) (ū (cl + ŷ t)) - ((Real.pi * sgn ccw / 2 : ℝ) * Complex.I) * phase (ŷ t)) *
          q t := by
      simp only [hσdef]; push_cast; ring
    rw [e, norm_mul]
    have hq1 : ‖q t‖ = 1 := by
      rw [hq]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hq1, mul_one]
    exact hb
  have hdrift := norm_image_sub_le_of_norm_deriv_le_segment' hgderiv hgbound 1 ⟨zero_le_one, le_rfl⟩
  have hq0 : q 0 = 1 := by simp [hq]
  have hq1 : ζ * q 1 = 1 := by
    rw [hζ, hq, ← Complex.exp_add]
    rw [show (Real.pi * σ / 2 * Complex.I + ((-(Real.pi * σ / 2) * (1 : ℝ) : ℝ) : ℂ) * Complex.I) = 0 by
      push_cast; ring]
    simp
  have hζn : ‖ζ‖ = 1 := by
    rw [hζ, show (Real.pi * σ / 2 * Complex.I : ℂ) = ((Real.pi * σ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hE : ‖phase (ŷ 1) - ζ * phase yx‖ ≤ 3 * Real.pi * δ / r := by
    have : phase (ŷ 1) - ζ * phase yx = ζ * (g 1 - g 0) := by
      simp only [hg, hq0, hŷ0]
      linear_combination (-(phase (ŷ 1))) * hq1
    rw [this, norm_mul, hζn, one_mul]
    simpa using hdrift
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hyx0 : yx ≠ 0 := by
    intro h0
    have : 0 < R₀ := by rw [hR₀]; linarith
    rw [hR₀def, h0] at this
    simp [sup] at this
  have hR₀l : R₀ < ℓ / 2 := by
    have : 0 ≤ δ / r := by positivity
    rw [hR₀]; linarith
  have hsr : sup (rot σ yx) = R₀ := sup_rot hσ1 yx
  have hrne : rot σ yx ≠ 0 := by
    intro h0
    have : 0 < R₀ := by rw [hR₀]; linarith
    rw [← hsr, h0] at this
    simp [sup] at this
  have hrec := norm_sub_le hrne (hne 1 h1)
  rw [hsr, phase_rot hσ hyx0] at hrec
  have hdist1 := (hconf 1 h1).1
  rw [← hsupρ 1 h1] at hdist1
  have hE' : ‖ζ * phase yx - phase (ŷ 1)‖ ≤ 3 * Real.pi * δ / r := by
    rw [norm_sub_rev]; exact hE
  have hR₀half : R₀ ≤ 1 / 2 := by linarith
  have hnorm : ‖rot σ yx - ŷ 1‖ ≤ 21 * δ / r := by
    refine hrec.trans ?_
    have hpi := Real.pi_lt_d2
    have hdr : 0 ≤ δ / r := by positivity
    have e1 : 2 * |R₀ - sup (ŷ 1)| ≤ 2 * (δ / r) := by
      have : |R₀ - sup (ŷ 1)| ≤ δ / r := by rw [abs_sub_comm]; exact hdist1
      linarith
    have e2 : 4 * R₀ * ‖ζ * phase yx - phase (ŷ 1)‖ ≤ 2 * (3 * Real.pi * δ / r) := by
      calc 4 * R₀ * ‖ζ * phase yx - phase (ŷ 1)‖ ≤ 4 * (1 / 2) * (3 * Real.pi * δ / r) :=
            mul_le_mul (by linarith) hE' (norm_nonneg _) (by norm_num)
        _ = 2 * (3 * Real.pi * δ / r) := by ring
    have e3 : 3 * Real.pi * δ / r = 3 * Real.pi * (δ / r) := by ring
    have e4 : 21 * δ / r = 21 * (δ / r) := by ring
    have e5 : Real.pi * (δ / r) ≤ 3.15 * (δ / r) := mul_le_mul_of_nonneg_right hpi.le hdr
    rw [e4]
    rw [e3] at e2
    linarith
  have hmap := turn_map_of_lt a₁ a₂ ℓ ccw hℓ1 x (by rw [← hyx]; exact hR₀l)
  rw [← hyx] at hmap
  rw [hmap]
  have hproj : project (φ 1 x) = project (cl + ŷ 1) := by
    have : φ 1 x = f 1 := rfl
    rw [this, hfŷ 1, project_add_lattice]
  rw [hproj]
  refine (dist_project_le_sup _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  refine (sup_le_norm _).trans ?_
  rw [norm_sub_rev]
  exact hnorm


/-! ## The points outside the square -/

theorem turnField_eq_zero_of_far (a₁ a₂ ℓ : ℝ) (ccw : Bool) (p : Plane)
    (h : ℓ / 2 ≤ dist (project p) (turnCenter a₁ a₂ ℓ)) :
    turnField a₁ a₂ ℓ ccw (project p) = 0 := by
  have e : project p = project (liftCenter a₁ a₂ ℓ + (p - liftCenter a₁ a₂ ℓ)) := by
    rw [add_sub_cancel]
  rw [e, turnField_project]
  rw [e, dist_center] at h
  simp only [squareField, sup] at h ⊢
  rw [if_neg (not_lt.2 h)]

theorem mollify_eq_zero_of_far (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ : ℝ} (hδ : 0 < δ) (p : Plane)
    (h : ℓ / 2 + δ ≤ dist (project p) (turnCenter a₁ a₂ ℓ)) :
    mollify δ (uT a₁ a₂ ℓ ccw) p = 0 := by
  unfold mollify
  have : ∀ z : Plane, (bump δ).normed volume z • uT a₁ a₂ ℓ ccw (p - z) = 0 := by
    intro z
    by_cases hz : (bump δ).normed volume z = 0
    · simp [hz]
    · have hzn := norm_lt_of_normed_ne hδ hz
      have h1 : dist (project p) (project (p - z)) ≤ δ := by
        refine (dist_project_le_sup _ _).trans ?_
        rw [sub_sub_cancel]
        exact ((sup_le_norm z).trans hzn.le)
      have h2 : ℓ / 2 ≤ dist (project (p - z)) (turnCenter a₁ a₂ ℓ) := by
        have := dist_triangle (project p) (project (p - z)) (turnCenter a₁ a₂ ℓ)
        linarith
      simp [uT, turnField_eq_zero_of_far a₁ a₂ ℓ ccw _ h2]
  exact (integral_congr_ae (Filter.Eventually.of_forall this)).trans (integral_zero _ _)

theorem flow_const_of_far (a₁ a₂ ℓ : ℝ) (ccw : Bool) {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (uT a₁ a₂ ℓ ccw)) φ) {x : Plane}
    (hx : ℓ / 2 + δ < dist (project x) (turnCenter a₁ a₂ ℓ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, φ t x = x := by
  set f : ℝ → Plane := fun t => φ t x with hf
  have hcontf : ContinuousOn f (Icc 0 1) := fun t ht => (hφ.2 x t ht).continuousWithinAt
  have gcont : ContinuousOn (fun t => dist (project (f t)) (turnCenter a₁ a₂ ℓ)) (Icc 0 1) :=
    (continuous_id.dist continuous_const).comp_continuousOn (continuous_project.comp_continuousOn hcontf)
  have hsub : Icc (0 : ℝ) 1 ⊆ {t | f t = x} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (hφ.1 x) ?_
    · have := hcontf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := x))
      rw [inter_comm] at this
      exact this
    · rintro t ⟨htx, ht0, ht1⟩ y hy
      have htx' : f t = x := htx
      have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
      have hg : ℓ / 2 + δ < dist (project (f t)) (turnCenter a₁ a₂ ℓ) := by rw [htx']; exact hx
      have hev := (gcont t hmem).eventually (lt_mem_nhds hg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hεP⟩ := hev
      set t' := min y (min (t + ε / 2) 1) with ht'
      have ht'1 : t < t' := lt_min hy (lt_min (by linarith) ht1)
      have ht'2 : t' ≤ y := min_le_left _ _
      have ht'3 : t' ≤ t + ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht'4 : t' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hzero : ∀ s ∈ Icc t t', mollify δ (uT a₁ a₂ ℓ ccw) (f s) = 0 := by
        intro s hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hs.1, hs.2.trans ht'4⟩
        have := hεP (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]) hs01
        exact mollify_eq_zero_of_far a₁ a₂ ℓ ccw hδ _ this.le
      have hconst := constant_of_has_deriv_right_zero (f := f) (a := t) (b := t')
        (hcontf.mono (Icc_subset_Icc ht0 ht'4)) (by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hs.1, hs.2.le.trans ht'4⟩
          have hd := hφ.2 x s hs01
          have hz := hzero s ⟨hs.1, hs.2.le⟩
          rw [hz] at hd
          exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hs01.1, hs.2.trans_le ht'4 |>.trans_le le_rfl |> fun h => by linarith [hs.2]⟩))
      refine ⟨t', ?_, ht'1, ht'2⟩
      have := hconst t' ⟨ht'1.le, le_rfl⟩
      show f t' = x
      rw [this, htx']
  exact fun t ht => hsub ht

/-! ## The exceptional set -/

theorem volume_closedBall_torus (c : TwoTorus) (b : ℝ) :
    volume (Metric.closedBall c b) = ENNReal.ofReal (min 1 (2 * b)) ^ 2 := by
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod]
  rw [AddCircle.volume_closedBall, AddCircle.volume_closedBall]
  ring

/-- The points of the torus near the center (`dist < 2r`) or near the boundary of the square. -/
def badSet (c : TwoTorus) (ℓ δ r : ℝ) : Set TwoTorus :=
  {z | dist z c < 2 * r} ∪ {z | ℓ / 2 - δ - δ / r < dist z c ∧ dist z c ≤ ℓ / 2 + δ}

theorem measurableSet_badSet (c : TwoTorus) (ℓ δ r : ℝ) : MeasurableSet (badSet c ℓ δ r) := by
  have hd : Continuous fun z : TwoTorus => dist z c := continuous_id.dist continuous_const
  refine MeasurableSet.union (isOpen_lt hd continuous_const).measurableSet
    (MeasurableSet.inter (isOpen_lt continuous_const hd).measurableSet
      (isClosed_le hd continuous_const).measurableSet)

theorem volume_badSet_le (c : TwoTorus) {ℓ δ r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8) (hℓ1 : ℓ ≤ 1)
    (hδ : 0 ≤ δ) (ha : 0 ≤ ℓ / 2 - δ - δ / r) :
    volume (badSet c ℓ δ r) ≤ ENNReal.ofReal (16 * r ^ 2 + 4 * (2 * δ + δ / r)) := by
  have hdr : 0 ≤ δ / r := by positivity
  set a := ℓ / 2 - δ - δ / r with ha'
  set b := ℓ / 2 + δ with hb
  have h1 : volume {z : TwoTorus | dist z c < 2 * r} ≤ ENNReal.ofReal (16 * r ^ 2) := by
    refine (measure_mono (fun z hz => (Metric.mem_closedBall.2 (le_of_lt hz)))).trans ?_
    rw [volume_closedBall_torus, min_eq_right (by linarith), ← ENNReal.ofReal_pow (by linarith)]
    apply le_of_eq; congr 1; ring
  have h2 : volume {z : TwoTorus | a < dist z c ∧ dist z c ≤ b} ≤
      ENNReal.ofReal (4 * (2 * δ + δ / r)) := by
    have hsub : {z : TwoTorus | a < dist z c ∧ dist z c ≤ b} ⊆
        Metric.closedBall c b \ Metric.closedBall c a := by
      intro z hz
      exact ⟨Metric.mem_closedBall.2 hz.2, fun h => absurd (Metric.mem_closedBall.1 h) (not_le.2 hz.1)⟩
    refine (measure_mono hsub).trans ?_
    have hfin : volume (Metric.closedBall c a) ≠ ⊤ := measure_closedBall_lt_top.ne
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet hfin]
    have hb0 : 0 ≤ 2 * b := by rw [hb]; linarith
    have hM : min 1 (2 * b) ≤ 2 * b := min_le_right _ _
    have hM0 : 0 ≤ min 1 (2 * b) := le_min zero_le_one hb0
    rw [volume_closedBall_torus, volume_closedBall_torus, min_eq_right (by linarith : 2 * a ≤ 1),
      ← ENNReal.ofReal_pow hM0, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * a)]
    calc ENNReal.ofReal (min 1 (2 * b) ^ 2) - ENNReal.ofReal ((2 * a) ^ 2)
        ≤ ENNReal.ofReal ((2 * b) ^ 2) - ENNReal.ofReal ((2 * a) ^ 2) := by
          refine tsub_le_tsub_right ?_ _
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hM0 hM 2)
      _ = ENNReal.ofReal ((2 * b) ^ 2 - (2 * a) ^ 2) :=
          (ENNReal.ofReal_sub _ (by positivity)).symm
      _ ≤ ENNReal.ofReal (4 * (2 * δ + δ / r)) := by
          apply ENNReal.ofReal_le_ofReal
          have e : (2 * b) ^ 2 - (2 * a) ^ 2 = 4 * ((b - a) * (b + a)) := by ring
          have e1 : b - a = 2 * δ + δ / r := by rw [hb, ha']; ring
          have e2 : b + a = ℓ - δ / r := by rw [hb, ha']; ring
          rw [e, e1, e2]
          have : 0 ≤ 2 * δ + δ / r := by positivity
          have : ℓ - δ / r ≤ 1 := by linarith
          nlinarith
  refine (measure_union_le _ _).trans ?_
  exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-! ## The theorem -/

theorem sup_rep_sub_center (a₁ a₂ ℓ : ℝ) (x : Plane) :
    sup (rep (x - liftCenter a₁ a₂ ℓ)) = dist (project x) (turnCenter a₁ a₂ ℓ) := by
  rw [← dist_center a₁ a₂ ℓ (x - liftCenter a₁ a₂ ℓ), add_sub_cancel]

/-- **`TurnStability`**, given the near-conservation of the Hamiltonian along the flows of the
mollified fields (part B). -/
theorem turnStability_of_hamiltonian
    (hH : ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → HamiltonianConserved a₁ a₂ ℓ ccw) :
    TurnStability := by
  intro a₁ a₂ ℓ ccw hℓ hℓ1 η hη
  set c := turnCenter a₁ a₂ ℓ with hc
  set r : ℝ := min (1 / 8) (η / 16) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr8 : r ≤ 1 / 8 := min_le_left _ _
  have hrη : r ≤ η / 16 := min_le_right _ _
  set δ₀ : ℝ := min (min (r ^ 2 / 2) (r / 4)) (min (r * η / 21) (min (r * ℓ / 4) (ℓ / 4))) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨δ₀, hδ₀pos, ?_⟩
  rintro δ ⟨hδ0, hδ1⟩ φ hφ
  have hδa : δ ≤ r ^ 2 / 2 := (hδ1.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδb : δ ≤ r / 4 := (hδ1.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδc : δ < r * η / 21 := hδ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ r * ℓ / 4 :=
    hδ1.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδe : δ ≤ ℓ / 4 :=
    hδ1.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdr : δ / r ≤ ℓ / 4 := by rw [div_le_iff₀ hr0]; linarith
  have hdrη : δ / r < η / 21 := by rw [div_lt_iff₀ hr0]; linarith
  have ha : 0 ≤ ℓ / 2 - δ - δ / r := by linarith
  -- the bad set
  have hsub : {x : Plane | x ∈ unitCell ∧
        η ≤ dist (project (φ 1 x)) ((Move.turn a₁ a₂ ℓ ccw).map (project x))} ⊆
      project ⁻¹' badSet c ℓ δ r ∩ cellAt 0 := by
    rintro x ⟨hx, hηx⟩
    refine ⟨?_, by simpa [cellAt] using hx⟩
    by_contra hbad
    simp only [mem_preimage, badSet, mem_union, mem_setOf_eq, not_or, not_lt, not_and, not_le] at hbad
    obtain ⟨h1, h2⟩ := hbad
    by_cases hout : ℓ / 2 + δ < dist (project x) c
    · have hconst := flow_const_of_far a₁ a₂ ℓ ccw hδ0 hφ hout 1 ⟨zero_le_one, le_rfl⟩
      have hmap := turn_map_of_ge a₁ a₂ ℓ ccw hℓ1 x
        (by rw [sup_rep_sub_center]; linarith)
      rw [hconst, hmap, dist_self] at hηx
      linarith
    · rw [not_lt] at hout
      have hin : dist (project x) c ≤ ℓ / 2 - δ - δ / r := by
        by_contra h3
        rw [not_le] at h3
        linarith [h2 h3]
      have := good_point a₁ a₂ ℓ ccw hℓ hℓ1 (hH a₁ a₂ ℓ ccw hℓ hℓ1) hδ0 hr0 hr8 hδa
        (by linarith) hφ h1 hin
      have e : 21 * δ / r = 21 * (δ / r) := by ring
      rw [e] at this
      linarith
  have hfin : volume (project ⁻¹' badSet c ℓ δ r ∩ cellAt 0) ≠ ⊤ := by
    rw [volume_lift_inter_cellAt (measurableSet_badSet c ℓ δ r) 0]
    exact measure_ne_top _ _
  calc volume.real {x : Plane | x ∈ unitCell ∧
          η ≤ dist (project (φ 1 x)) ((Move.turn a₁ a₂ ℓ ccw).map (project x))}
      ≤ volume.real (project ⁻¹' badSet c ℓ δ r ∩ cellAt 0) := measureReal_mono hsub hfin
    _ = (volume (badSet c ℓ δ r)).toReal := by
        rw [Measure.real, volume_lift_inter_cellAt (measurableSet_badSet c ℓ δ r) 0]
    _ ≤ η := by
        refine ENNReal.toReal_le_of_le_ofReal hη.le ?_
        refine (volume_badSet_le c hr0 hr8 hℓ1 hδ0.le ha).trans (ENNReal.ofReal_le_ofReal ?_)
        have e1 : 16 * r ^ 2 ≤ η / 8 := by nlinarith
        have e2 : 4 * (2 * δ + δ / r) ≤ η * (3 / 4) := by nlinarith
        linarith

end Superexponential.Ambrosio.Turn
