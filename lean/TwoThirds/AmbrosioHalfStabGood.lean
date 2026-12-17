import TwoThirds.AmbrosioHalfStabHam
import Superexponential.Ambrosio.TurnStability

/-!
# Stability of the half turn: the good points (part C)

The copy of Superexponential's `good_point` (`TurnStability.lean`) in the scaled centered
coordinates `z = S Y` of `AmbrosioHalfBase.lean`, with `δ' = 2δ/(wh)`:

* `AmbrosioHalfStab_phase_bound`: inside the rectangle, `δ'` away from its boundary and at action
  `≥ r`, the phase `E = phase z` turns along the mollified field at speed `iπ` up to `6πδ'/r`
  (the mollified field is an average of `S⁻¹ (2 • squareField 1 1)`, and Superexponential's
  `phase_speed`).
* `AmbrosioHalfStab_good`: at a point with `2r ≤ sup z ≤ 1/2 - δ' - δ'/r`, the time-one map of a flow
  of the mollified field is within `40 δ'/r` of the half turn. The action is nearly conserved
  (`AmbrosioHalfStab_conserved` and `Turn.confine`), so the trajectory stays inside the rectangle;
  the phase advances by `π` up to `6πδ'/r`; and `(action, phase)` reconstruct the point
  (`Turn.norm_sub_le`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project lattice measurable_project)
open Superexponential.Ambrosio (mollify IsFlow bump)
open Superexponential.Ambrosio.Turn

/-- The scaled field at `c̃ + v`, for `v` in the centered cell. -/
theorem AmbrosioHalfStab_S_u (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {v : Plane}
    (hv : sup v < 1 / 2) :
    AmbrosioHalf_S w h ((halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v)) =
      (2 : ℝ) • squareField 1 1 (AmbrosioHalf_S w h v) := by
  have hc : ctr (x₀ + w / 2) (y₀ + h / 2) 0 (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v) = v := by
    unfold ctr; rw [add_sub_cancel_left, rep_eq_self hv]
  rw [Function.comp_apply, AmbrosioHalf_field x₀ y₀ hw hh, AmbrosioHalf_z, hc]

theorem AmbrosioHalfStab_integrable (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (δ : ℝ)
    (p : Plane) :
    Integrable (fun ζ => (bump δ).normed volume ζ • (halfField x₀ y₀ w h ∘ project) (p - ζ)) volume := by
  refine Integrable.mono' (g := fun ζ => 2 * max w h * (bump δ).normed volume ζ)
    ((ContDiffBump.integrable_normed _).const_mul _) ?_ ?_
  · refine (ContDiffBump.continuous_normed _).aestronglyMeasurable.smul ?_
    exact ((halfField_measurable x₀ y₀ w h).comp
      (measurable_project.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun ζ => ?_
    rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (HalfField_hField_norm hw hh _)
      (ContDiffBump.nonneg_normed _ _)

/-- **Mollified phase speed.** -/
theorem AmbrosioHalfStab_phase_bound (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {δ δ' r : ℝ} (hδ : 0 < δ) (hδδ : (1 / w + 1 / h) * δ ≤ δ') (hr : 0 < r)
    (h4 : 4 * δ' ≤ r) {v : Plane} (hyr : r ≤ sup (AmbrosioHalf_S w h v))
    (hy : sup (AmbrosioHalf_S w h v) ≤ 1 / 2 - δ') :
    ‖phaseDeriv (AmbrosioHalf_S w h v) (AmbrosioHalf_S w h
        (mollify δ (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v))) -
      (Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_S w h v)‖ ≤ 6 * Real.pi * δ' / r := by
  set ρ := (bump δ).normed volume with hρ
  have hM0 : 0 < 1 / w + 1 / h := add_pos (one_div_pos.2 hw) (one_div_pos.2 hh)
  have hint := AmbrosioHalfStab_integrable x₀ y₀ hw hh δ (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v)
  have e1 : phaseDeriv (AmbrosioHalf_S w h v) (AmbrosioHalf_S w h
        (mollify δ (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v))) =
      ∫ ζ, ((phaseDeriv (AmbrosioHalf_S w h v)).comp (AmbrosioHalf_S w h))
        (ρ ζ • (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v - ζ)) :=
    by
      unfold mollify
      exact (ContinuousLinearMap.integral_comp_comm
        ((phaseDeriv (AmbrosioHalf_S w h v)).comp (AmbrosioHalf_S w h)) hint).symm
  have hκ : (Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_S w h v) =
      ∫ ζ, ρ ζ • ((Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_S w h v)) := by
    rw [integral_smul_const, hρ, ContDiffBump.integral_normed, one_smul]
  have hint2 := ((phaseDeriv (AmbrosioHalf_S w h v)).comp (AmbrosioHalf_S w h)).integrable_comp hint
  have hint3 : Integrable (fun ζ => ρ ζ • ((Real.pi : ℂ) * Complex.I *
      phase (AmbrosioHalf_S w h v))) volume :=
    (ContDiffBump.integrable_normed _).smul_const _
  rw [e1, hκ, ← integral_sub hint2 hint3]
  have hB : ∫ ζ, ρ ζ * (6 * Real.pi * δ' / r) = 6 * Real.pi * δ' / r := by
    rw [integral_mul_const, hρ, ContDiffBump.integral_normed, one_mul]
  rw [← hB]
  refine norm_integral_le_of_norm_le ((ContDiffBump.integrable_normed _).mul_const _) ?_
  refine Eventually.of_forall fun ζ => ?_
  have hb : (bump δ).normed volume ζ = ρ ζ := by rw [hρ]
  simp only [hb]
  by_cases hz : ρ ζ = 0
  · simp [hz]
  · have hzn : ‖ζ‖ < δ := norm_lt_of_normed_ne hδ hz
    have hρ0 : 0 < ρ ζ := lt_of_le_of_ne (ContDiffBump.nonneg_normed _ _) (Ne.symm hz)
    have hSz : ‖AmbrosioHalf_S w h ζ‖ < δ' := by
      have h1 := AmbrosioHalf_norm_S_le hw hh ζ
      have h2 : (1 / w + 1 / h) * ‖ζ‖ < (1 / w + 1 / h) * δ := mul_lt_mul_of_pos_left hzn hM0
      linarith
    have hsv : sup (v - ζ) < 1 / 2 := by
      have h1 := AmbrosioHalf_sup_le hw hw1 hh hh1 (v - ζ)
      rw [map_sub] at h1
      have h2 := sup_sub_le (AmbrosioHalf_S w h v) (AmbrosioHalf_S w h ζ)
      have h3 : 0 < δ' := lt_of_le_of_lt (norm_nonneg _) hSz
      linarith
    have hu : AmbrosioHalf_S w h ((halfField x₀ y₀ w h ∘ project)
        (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v - ζ)) =
        (2 : ℝ) • squareField 1 1 (AmbrosioHalf_S w h v - AmbrosioHalf_S w h ζ) := by
      rw [show liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v - ζ =
          liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + (v - ζ) by abel,
        AmbrosioHalfStab_S_u x₀ y₀ hw hh hsv, map_sub]
    have hps := phase_speed (σ := 1) (ℓ := 1) (δ := δ') (r := r) (by norm_num)
      (y := AmbrosioHalf_S w h v) (z := AmbrosioHalf_S w h ζ) hr hyr h4 hy hSz
    have e : ((phaseDeriv (AmbrosioHalf_S w h v)).comp (AmbrosioHalf_S w h))
          (ρ ζ • (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + v - ζ)) -
        ρ ζ • ((Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_S w h v)) =
        ((ρ ζ * 2 : ℝ) : ℂ) * (phaseDeriv (AmbrosioHalf_S w h v)
          (squareField 1 1 (AmbrosioHalf_S w h v - AmbrosioHalf_S w h ζ)) -
          ((Real.pi * 1 / 2 : ℝ) * Complex.I) * phase (AmbrosioHalf_S w h v)) := by
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hu, map_smul]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ρ ζ * 2 * ‖phaseDeriv (AmbrosioHalf_S w h v)
          (squareField 1 1 (AmbrosioHalf_S w h v - AmbrosioHalf_S w h ζ)) -
          ((Real.pi * 1 / 2 : ℝ) * Complex.I) * phase (AmbrosioHalf_S w h v)‖
        ≤ ρ ζ * 2 * (3 * Real.pi * δ' / r) := mul_le_mul_of_nonneg_left hps (by positivity)
      _ = ρ ζ * (6 * Real.pi * δ' / r) := by ring

/-- **The good points.** -/
theorem AmbrosioHalfStab_good (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {δ δ' r : ℝ} (hδ : 0 < δ) (hδ' : δ' = 2 * δ / (w * h)) (hr : 0 < r)
    (hr8 : r ≤ 1 / 8) (hδr : δ' ≤ r ^ 2 / 2) (h4 : 4 * δ' ≤ r) {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (halfField x₀ y₀ w h ∘ project)) φ) {x : Plane}
    (hx1 : 2 * r ≤ sup (AmbrosioHalf_z x₀ y₀ w h x))
    (hx2 : sup (AmbrosioHalf_z x₀ y₀ w h x) ≤ 1 / 2 - δ' - δ' / r) :
    dist (project (φ 1 x)) ((Move.half x₀ y₀ w h).map (project x)) ≤ 40 * δ' / r := by
  have hw' := hw.ne'
  have hh' := hh.ne'
  have hwh : 0 < w * h := mul_pos hw hh
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hdr : 0 ≤ δ' / r := by positivity
  have hM : (1 / w + 1 / h) * δ ≤ δ' := by
    rw [hδ']
    have e : (1 / w + 1 / h) * δ = (w + h) * δ / (w * h) := by
      first | (field_simp; ring) | field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hwh.le
  set ŷ : ℝ → Plane := fun t => φ t x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 -
    lattice (nearest (x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)) with hŷ
  have hfŷ : ∀ t, φ t x = liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t +
      lattice (nearest (x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)) := by
    intro t; simp only [hŷ]; abel
  have hŷ0 : ŷ 0 = ctr (x₀ + w / 2) (y₀ + h / 2) 0 x := by
    simp only [hŷ, hφ.1 x]; rfl
  have hlat : ∀ (p : Plane) (k : Fin 2 → ℤ),
      (halfField x₀ y₀ w h ∘ project) (p + lattice k) = (halfField x₀ y₀ w h ∘ project) p :=
    fun p k => by
      simp only [Function.comp_apply, Superexponential.project_add_lattice]
  have hper : ∀ t, mollify δ (halfField x₀ y₀ w h ∘ project) (φ t x) =
      mollify δ (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t) := by
    intro t; rw [hfŷ t]; exact mollify_lattice δ hlat _ _
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ŷ (mollify δ (halfField x₀ y₀ w h ∘ project)
      (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t)) (Icc 0 1) t := by
    intro t ht
    have := ((hφ.2 x t ht).sub_const (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)).sub_const
      (lattice (nearest (x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)))
    rw [← hper t]
    exact this
  have hcont : ContinuousOn ŷ (Icc 0 1) := fun t ht => (hderiv t ht).continuousWithinAt
  have hctr : ∀ t, ctr (x₀ + w / 2) (y₀ + h / 2) 0 (φ t x) =
      Superexponential.Ambrosio.Turn.rep (ŷ t) := by
    intro t
    show Superexponential.Ambrosio.Turn.rep (φ t x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0) = _
    rw [hfŷ t, show liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t +
        lattice (nearest (x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)) -
        liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 =
        ŷ t + lattice (nearest (x - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0)) by abel,
      Superexponential.Ambrosio.Turn.Ham.rep_add_lattice]
  have hR₀ : sup (AmbrosioHalf_z x₀ y₀ w h x) = sup (AmbrosioHalf_S w h (ŷ 0)) := by
    rw [hŷ0]; rfl
  have hR₀half : sup (AmbrosioHalf_z x₀ y₀ w h x) < 1 / 2 := by linarith
  -- the action is nearly conserved
  have hconf : ∀ t ∈ Icc (0 : ℝ) 1,
      |sup (AmbrosioHalf_S w h (Superexponential.Ambrosio.Turn.rep (ŷ t))) -
          sup (AmbrosioHalf_z x₀ y₀ w h x)| ≤ δ' / r ∧
        r ≤ sup (AmbrosioHalf_S w h (Superexponential.Ambrosio.Turn.rep (ŷ t))) ∧
        sup (AmbrosioHalf_S w h (Superexponential.Ambrosio.Turn.rep (ŷ t))) ≤ 1 / 2 - δ' := by
    intro t ht
    have hc := AmbrosioHalfStab_conserved x₀ y₀ hw hw1 hh hh1 hδ hφ x t ht
    have hzt : AmbrosioHalf_z x₀ y₀ w h (φ t x) =
        AmbrosioHalf_S w h (Superexponential.Ambrosio.Turn.rep (ŷ t)) := by
      rw [AmbrosioHalf_z, hctr t]
    simp only [AmbrosioHalfStab_H] at hc
    rw [hzt, min_eq_left hR₀half.le, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * w * h)]
      at hc
    have e2 : 2 * (2 * w * h * (1 / w + 1 / h)) * δ = 2 * w * h * (2 * ((1 / w + 1 / h) * δ)) := by
      ring
    rw [e2] at hc
    have hc' := le_of_mul_le_mul_left hc (by positivity)
    exact confine one_pos le_rfl hδ'0 hr hr8 hδr hx1 hx2 (sup_nonneg _) (by linarith)
  -- the trajectory stays in the centered cell
  have hS : ContinuousOn (fun t => sup (ŷ t)) (Icc 0 1) := continuous_sup.comp_continuousOn hcont
  have hŷ0s : sup (ŷ 0) ≤ sup (AmbrosioHalf_z x₀ y₀ w h x) := by
    rw [hŷ0]; exact AmbrosioHalf_sup_le hw hw1 hh hh1 _
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, sup (ŷ t) < 1 / 2 := by
    intro t ht
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : (1 / 2 - δ' / 2 : ℝ) ∈ Icc (sup (ŷ 0)) (sup (ŷ t)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1
      (hS.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    simp only at hs'
    have hlt' : sup (ŷ s) < 1 / 2 := by linarith
    have h3 := (hconf s hs1).2.2
    rw [rep_eq_self hlt'] at h3
    have h5 := AmbrosioHalf_sup_le hw hw1 hh hh1 (ŷ s)
    linarith
  have hconf' : ∀ t ∈ Icc (0 : ℝ) 1,
      |sup (AmbrosioHalf_S w h (ŷ t)) - sup (AmbrosioHalf_z x₀ y₀ w h x)| ≤ δ' / r ∧
        r ≤ sup (AmbrosioHalf_S w h (ŷ t)) ∧ sup (AmbrosioHalf_S w h (ŷ t)) ≤ 1 / 2 - δ' := by
    intro t ht
    have := hconf t ht
    rwa [rep_eq_self (hlt t ht)] at this
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, AmbrosioHalf_S w h (ŷ t) ≠ 0 := by
    intro t ht h0
    have := (hconf' t ht).2.1
    rw [h0] at this
    simp [sup] at this
    linarith
  -- the phase
  set q : ℝ → ℂ := fun t => Complex.exp (((-Real.pi * t : ℝ) : ℂ) * Complex.I) with hq
  have hqderiv : ∀ t, HasDerivAt q (q t * (((-Real.pi : ℝ) : ℂ) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (-Real.pi * t : ℝ)) (-Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (-Real.pi)
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    simpa [hq, mul_comm] using h2
  set g : ℝ → ℂ := fun t => phase (AmbrosioHalf_S w h (ŷ t)) * q t with hg
  have hgderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (phaseDeriv (AmbrosioHalf_S w h (ŷ t)) (AmbrosioHalf_S w h (mollify δ
          (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t))) * q t +
        phase (AmbrosioHalf_S w h (ŷ t)) * (q t * (((-Real.pi : ℝ) : ℂ) * Complex.I)))
      (Icc 0 1) t := by
    intro t ht
    have h1 := (hasFDerivAt_phase (hne t ht)).comp_hasDerivWithinAt t
      ((AmbrosioHalf_S w h).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht))
    exact h1.mul (hqderiv t).hasDerivWithinAt
  have hgbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖phaseDeriv (AmbrosioHalf_S w h (ŷ t)) (AmbrosioHalf_S w h (mollify δ
          (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t))) * q t +
        phase (AmbrosioHalf_S w h (ŷ t)) * (q t * (((-Real.pi : ℝ) : ℂ) * Complex.I))‖ ≤
        6 * Real.pi * δ' / r := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hb := AmbrosioHalfStab_phase_bound x₀ y₀ hw hw1 hh hh1 hδ hM hr h4 (v := ŷ t)
      (hconf' t ht').2.1 (hconf' t ht').2.2
    have e : phaseDeriv (AmbrosioHalf_S w h (ŷ t)) (AmbrosioHalf_S w h (mollify δ
          (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t))) * q t +
        phase (AmbrosioHalf_S w h (ŷ t)) * (q t * (((-Real.pi : ℝ) : ℂ) * Complex.I)) =
        (phaseDeriv (AmbrosioHalf_S w h (ŷ t)) (AmbrosioHalf_S w h (mollify δ
          (halfField x₀ y₀ w h ∘ project) (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ t))) -
          (Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_S w h (ŷ t))) * q t := by
      push_cast; ring
    rw [e, norm_mul]
    have hq1 : ‖q t‖ = 1 := by rw [hq]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hq1, mul_one]
    exact hb
  have hdrift := norm_image_sub_le_of_norm_deriv_le_segment' hgderiv hgbound 1
    ⟨zero_le_one, le_rfl⟩
  have hq0 : q 0 = 1 := by simp [hq]
  have hq1 : q 1 = -1 := by
    simp only [hq]
    have e : ((-Real.pi * 1 : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hE : ‖phase (AmbrosioHalf_S w h (ŷ 1)) + phase (AmbrosioHalf_S w h (ŷ 0))‖ ≤
      6 * Real.pi * δ' / r := by
    have e : g 1 - g 0 = -(phase (AmbrosioHalf_S w h (ŷ 1)) + phase (AmbrosioHalf_S w h (ŷ 0))) := by
      simp only [hg, hq0, hq1]; ring
    rw [e, norm_neg] at hdrift
    simpa using hdrift
  -- the reconstruction
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx0 : AmbrosioHalf_S w h (ŷ 0) ≠ 0 := hne 0 h0
  have hneg : -AmbrosioHalf_S w h (ŷ 0) ≠ 0 := neg_ne_zero.mpr hx0
  have hrec := norm_sub_le (hne 1 h1) hneg
  have hph : phase (AmbrosioHalf_S w h (ŷ 1)) - phase (-AmbrosioHalf_S w h (ŷ 0)) =
      phase (AmbrosioHalf_S w h (ŷ 1)) + phase (AmbrosioHalf_S w h (ŷ 0)) := by
    rw [AmbrosioHalf_phase_neg hx0, sub_neg_eq_add]
  have hsupneg : sup (-AmbrosioHalf_S w h (ŷ 0)) = sup (AmbrosioHalf_S w h (ŷ 0)) := by
    simp only [sup, PiLp.neg_apply, abs_neg]
  rw [hph, hsupneg, ← hR₀] at hrec
  have hd1 := (hconf' 1 h1).1
  have hs1 := (hconf' 1 h1).2.2
  have hnorm : ‖AmbrosioHalf_S w h (ŷ 1) - -AmbrosioHalf_S w h (ŷ 0)‖ ≤ 40 * δ' / r := by
    refine hrec.trans ?_
    have hpi := Real.pi_lt_d2
    have e2 : 4 * sup (AmbrosioHalf_S w h (ŷ 1)) *
        ‖phase (AmbrosioHalf_S w h (ŷ 1)) + phase (AmbrosioHalf_S w h (ŷ 0))‖ ≤
        2 * (6 * Real.pi * δ' / r) := by
      calc 4 * sup (AmbrosioHalf_S w h (ŷ 1)) *
            ‖phase (AmbrosioHalf_S w h (ŷ 1)) + phase (AmbrosioHalf_S w h (ŷ 0))‖
          ≤ 4 * (1 / 2) * (6 * Real.pi * δ' / r) :=
            mul_le_mul (by linarith) hE (norm_nonneg _) (by norm_num)
        _ = 2 * (6 * Real.pi * δ' / r) := by ring
    have e3 : 6 * Real.pi * δ' / r = 6 * Real.pi * (δ' / r) := by ring
    have e4 : 40 * δ' / r = 40 * (δ' / r) := by ring
    have e5 : Real.pi * (δ' / r) ≤ 3.15 * (δ' / r) := mul_le_mul_of_nonneg_right hpi.le hdr
    have e6 : |sup (AmbrosioHalf_S w h (ŷ 1)) - sup (AmbrosioHalf_z x₀ y₀ w h x)| ≤ δ' / r := hd1
    rw [e4]
    rw [e3] at e2
    linarith
  -- the half turn of `x`
  have hyx : AmbrosioHalf_S w h (ŷ 0) = AmbrosioHalf_z x₀ y₀ w h x := by rw [hŷ0]; rfl
  have hsy : sup (-ŷ 0) < 1 / 2 := by
    have : sup (-ŷ 0) = sup (ŷ 0) := by simp only [sup, PiLp.neg_apply, abs_neg]
    rw [this]; exact hlt 0 h0
  have hc' : ctr (x₀ + w / 2) (y₀ + h / 2) 0 (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + -ŷ 0) =
      -ŷ 0 := by
    unfold ctr; rw [add_sub_cancel_left, rep_eq_self hsy]
  have hneg' : AmbrosioHalf_z x₀ y₀ w h (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + -ŷ 0) =
      -AmbrosioHalf_z x₀ y₀ w h x := by
    show AmbrosioHalf_S w h (ctr (x₀ + w / 2) (y₀ + h / 2) 0
      (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + -ŷ 0)) = _
    rw [hc', map_neg,
      hyx]
  rw [← AmbrosioHalf_map_of_neg hw hw1 hh hh1 hR₀half hneg']
  have hproj : project (φ 1 x) = project (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ 1) := by
    rw [hfŷ 1, Superexponential.project_add_lattice]
  rw [hproj]
  refine (dist_project_le_sup _ _).trans ?_
  rw [show liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + ŷ 1 -
      (liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 + -ŷ 0) = ŷ 1 + ŷ 0 by abel]
  refine (AmbrosioHalf_sup_le hw hw1 hh hh1 _).trans ((sup_le_norm _).trans ?_)
  rw [map_add, show AmbrosioHalf_S w h (ŷ 1) + AmbrosioHalf_S w h (ŷ 0) =
    AmbrosioHalf_S w h (ŷ 1) - -AmbrosioHalf_S w h (ŷ 0) by abel]
  exact hnorm

end TwoThirds
