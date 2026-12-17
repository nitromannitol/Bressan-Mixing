import TwoThirds.AmbrosioHalf
import TwoThirds.AmbrosioHamiltonian

/-!
# The Hamiltonian of the half turn (tex 443)

`H = 2wh · G` with `G = min(max(|Y₀|/w, |Y₁|/h), 1/2)² = min(sup z, 1/2)²` in the scaled centered
coordinates `z = S Y` of `AmbrosioHalfBase.lean` (`AmbrosioHalfStab_H`).

* `AmbrosioHalfStab_lipschitz`: `H` is `2wh (1/w + 1/h)`-Lipschitz.
* `AmbrosioHalfStab_ae_field`: the field of the half turn is `J ∇H` almost everywhere (off the null
  set `AmbrosioHalf_N`): on `|Y₁|/h < |Y₀|/w < 1/2`, `∂₀H = 4h Y₀/w` and `∂₁H = 0`; on
  `|Y₀|/w < |Y₁|/h < 1/2`, `∂₀H = 0` and `∂₁H = 4w Y₁/h`; outside the rectangle `H` is locally
  constant.
* `AmbrosioHalfStab_conserved`: part B (`AmbrosioHam_conserved`) for this `H`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project measurable_project)
open Superexponential.Ambrosio (mollify IsFlow)
open Superexponential.Ambrosio.Turn

/-- The Hamiltonian `2wh · min(sup z, 1/2)²` of the half turn. -/
def AmbrosioHalfStab_H (x₀ y₀ w h : ℝ) (p : Plane) : ℝ :=
  2 * w * h * min (sup (AmbrosioHalf_z x₀ y₀ w h p)) (1 / 2) ^ 2

theorem AmbrosioHalfStab_lipschitz (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    LipschitzWith (2 * w * h * (1 / w + 1 / h)).toNNReal (AmbrosioHalfStab_H x₀ y₀ w h) := by
  have hM : 0 ≤ 1 / w + 1 / h := by
    have := one_div_pos.2 hw; have := one_div_pos.2 hh; linarith
  have hwh : 0 < 2 * w * h := by positivity
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hz : |sup (AmbrosioHalf_z x₀ y₀ w h p) - sup (AmbrosioHalf_z x₀ y₀ w h q)| ≤
      (1 / w + 1 / h) * dist p q := by
    have := (AmbrosioHalf_lipschitz_act x₀ y₀ hw hh).dist_le_mul p q
    rwa [Real.dist_eq, Real.coe_toNNReal _ hM] at this
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [AmbrosioHalfStab_H]
  set s := sup (AmbrosioHalf_z x₀ y₀ w h p)
  set s' := sup (AmbrosioHalf_z x₀ y₀ w h q)
  have hs : 0 ≤ s := sup_nonneg _
  have hs' : 0 ≤ s' := sup_nonneg _
  have h3 : 0 ≤ min s (1 / 2) := le_min hs (by norm_num)
  have h4 : 0 ≤ min s' (1 / 2) := le_min hs' (by norm_num)
  have h1 : min s (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h2 : min s' (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h5 : |min s (1 / 2) - min s' (1 / 2)| ≤ |s - s'| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have e : 2 * w * h * min s (1 / 2) ^ 2 - 2 * w * h * min s' (1 / 2) ^ 2 =
      2 * w * h * ((min s (1 / 2) - min s' (1 / 2)) * (min s (1 / 2) + min s' (1 / 2))) := by
    ring
  rw [e, abs_mul, abs_of_pos hwh, abs_mul, abs_of_nonneg (add_nonneg h3 h4)]
  have key : |min s (1 / 2) - min s' (1 / 2)| * (min s (1 / 2) + min s' (1 / 2)) ≤
      (1 / w + 1 / h) * dist p q := by
    calc |min s (1 / 2) - min s' (1 / 2)| * (min s (1 / 2) + min s' (1 / 2))
        ≤ |s - s'| * 1 := mul_le_mul h5 (by linarith) (add_nonneg h3 h4) (abs_nonneg _)
      _ ≤ (1 / w + 1 / h) * dist p q := by rw [mul_one]; exact hz
  calc 2 * w * h * (|min s (1 / 2) - min s' (1 / 2)| * (min s (1 / 2) + min s' (1 / 2)))
      ≤ 2 * w * h * ((1 / w + 1 / h) * dist p q) := mul_le_mul_of_nonneg_left key hwh.le
    _ = 2 * w * h * (1 / w + 1 / h) * dist p q := by ring

/-- Outside the rectangle, `H` is locally constant. -/
theorem AmbrosioHalfStab_lineDeriv_far (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    {p : Plane} (hp : 1 / 2 < sup (AmbrosioHalf_z x₀ y₀ w h p)) (v : Plane) :
    lineDeriv ℝ (AmbrosioHalfStab_H x₀ y₀ w h) p v = 0 := by
  have hR : Continuous fun q => sup (AmbrosioHalf_z x₀ y₀ w h q) :=
    (AmbrosioHalf_lipschitz_act x₀ y₀ hw hh).continuous
  have hc : Continuous fun t : ℝ => sup (AmbrosioHalf_z x₀ y₀ w h (p + t • v)) :=
    hR.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : 1 / 2 < sup (AmbrosioHalf_z x₀ y₀ w h (p + (0 : ℝ) • v)) := by simpa using hp
  have hev := (hc.tendsto 0).eventually (lt_mem_nhds h0)
  have : (fun t : ℝ => AmbrosioHalfStab_H x₀ y₀ w h (p + t • v)) =ᶠ[𝓝 0]
      fun _ => 2 * w * h * (1 / 2) ^ 2 := by
    filter_upwards [hev] with t ht
    simp only [AmbrosioHalfStab_H, min_eq_right ht.le]
  unfold lineDeriv
  rw [this.deriv_eq]; simp

/-- Near a point of the plane whose centered coordinates have `sup < 1/2`, they move by
translation. -/
theorem AmbrosioHalfStab_near (a b : ℝ) {p v : Plane} (hp : sup (ctr a b 0 p) < 1 / 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ctr a b 0 (p + t • v) = ctr a b 0 p + t • v := by
  have hc : Continuous fun t : ℝ => sup (ctr a b 0 p + t • v) := by
    unfold sup; fun_prop
  have h0 : sup (ctr a b 0 p + (0 : ℝ) • v) < 1 / 2 := by simpa using hp
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with t ht
  exact Superexponential.Ambrosio.Turn.Ham.Y_add a b 0 p _ ht

theorem AmbrosioHalfStab_deriv_sq (c d k : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t : ℝ => k * ((c + t * d) / w) ^ 2) (k * 2 * (c / w) * (d / w)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (c + t * d) / w) (d / w) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add c).div_const w
  have h2 := (h1.fun_pow 2).const_mul k
  refine h2.congr_deriv ?_
  first | (norm_num; ring) | norm_num | ring

theorem AmbrosioHalfStab_lineDeriv_A (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {p : Plane} (hp : sup (AmbrosioHalf_z x₀ y₀ w h p) < 1 / 2)
    (hA : |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h < |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w)
    (v : Plane) :
    lineDeriv ℝ (AmbrosioHalfStab_H x₀ y₀ w h) p v =
      2 * w * h * 2 * (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 / w) * (v 0 / w) := by
  have hp' : max (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w)
      (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h) < 1 / 2 := by
    rwa [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh] at hp
  have hY : sup (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p) < 1 / 2 :=
    (AmbrosioHalf_sup_le hw hw1 hh hh1 _).trans_lt hp
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h <
      |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w := by
    have h1 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h := by
      fun_prop
    have h2 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w := by
      fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hA)
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w < 1 / 2 := by
    have h2 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w := by
      fun_prop
    exact h2.continuousAt.eventually_lt continuousAt_const
      (by simpa using (le_max_left _ _).trans_lt hp')
  have : (fun t : ℝ => AmbrosioHalfStab_H x₀ y₀ w h (p + t • v)) =ᶠ[𝓝 0]
      fun t => 2 * w * h * ((ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0) / w) ^ 2 := by
    filter_upwards [AmbrosioHalfStab_near _ _ (v := v) hY, c1, c2] with t ht h1 h2
    rw [AmbrosioHalfStab_H, AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh, ht]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [max_eq_left h1.le, min_eq_left h2.le, div_pow, div_pow, sq_abs]
  unfold lineDeriv
  rw [this.deriv_eq, (AmbrosioHalfStab_deriv_sq _ _ _ hw).deriv]

theorem AmbrosioHalfStab_lineDeriv_B (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {p : Plane} (hp : sup (AmbrosioHalf_z x₀ y₀ w h p) < 1 / 2)
    (hB : |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w < |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h)
    (v : Plane) :
    lineDeriv ℝ (AmbrosioHalfStab_H x₀ y₀ w h) p v =
      2 * w * h * 2 * (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 / h) * (v 1 / h) := by
  have hp' : max (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w)
      (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h) < 1 / 2 := by
    rwa [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh] at hp
  have hY : sup (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p) < 1 / 2 :=
    (AmbrosioHalf_sup_le hw hw1 hh hh1 _).trans_lt hp
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w <
      |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h := by
    have h1 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 + t * v 0| / w := by
      fun_prop
    have h2 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h := by
      fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hB)
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h < 1 / 2 := by
    have h2 : Continuous fun t : ℝ => |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1| / h := by
      fun_prop
    exact h2.continuousAt.eventually_lt continuousAt_const
      (by simpa using (le_max_right _ _).trans_lt hp')
  have : (fun t : ℝ => AmbrosioHalfStab_H x₀ y₀ w h (p + t • v)) =ᶠ[𝓝 0]
      fun t => 2 * w * h * ((ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 + t * v 1) / h) ^ 2 := by
    filter_upwards [AmbrosioHalfStab_near _ _ (v := v) hY, c1, c2] with t ht h1 h2
    rw [AmbrosioHalfStab_H, AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh, ht]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [max_eq_right h1.le, min_eq_left h2.le, div_pow, div_pow, sq_abs]
  unfold lineDeriv
  rw [this.deriv_eq, (AmbrosioHalfStab_deriv_sq _ _ _ hh).deriv]

theorem AmbrosioHalfStab_field_eq (x₀ y₀ w h : ℝ) (p : Plane) :
    halfField x₀ y₀ w h (project p) =
      hField w h (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0, ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1) := by
  show hField w h (HalfFlow_cen x₀ y₀ w h p) = _
  rw [AmbrosioHalf_cen]

/-- Almost everywhere, the field of the half turn is `J ∇H`. -/
theorem AmbrosioHalfStab_ae_field (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) :
    ∀ᵐ p : Plane, halfField x₀ y₀ w h (project p) 0 =
        -lineDeriv ℝ (AmbrosioHalfStab_H x₀ y₀ w h) p (EuclideanSpace.single 1 1) ∧
      halfField x₀ y₀ w h (project p) 1 =
        lineDeriv ℝ (AmbrosioHalfStab_H x₀ y₀ w h) p (EuclideanSpace.single 0 1) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (AmbrosioHalf_volume_N (x₀ + w / 2) (y₀ + h / 2) hw hh)] with p hp
  have hne : sup (AmbrosioHalf_z x₀ y₀ w h p) ≠ 1 / 2 :=
    fun H' => hp (AmbrosioHalf_mem_N_of_sup x₀ y₀ hw hh H')
  rcases lt_or_gt_of_ne hne with hin | hout
  · have hd : |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w ≠
        |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h := by
      intro H'
      apply hp
      refine Or.inl (Or.inl ?_)
      show h * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| = w * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1|
      rw [div_eq_div_iff hw.ne' hh.ne'] at H'
      linear_combination H'
    have hmax : max (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w)
        (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h) < 1 / 2 := by
      rwa [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh] at hin
    rw [AmbrosioHalfStab_field_eq]
    rcases lt_or_gt_of_ne hd with hB | hA
    · rw [AmbrosioHalfStab_lineDeriv_B x₀ y₀ hw hw1 hh hh1 hin hB,
        AmbrosioHalfStab_lineDeriv_B x₀ y₀ hw hw1 hh hh1 hin hB]
      have hnA : ¬ (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h <
          |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w) := not_lt.2 hB.le
      simp only [hField, if_pos hmax, if_neg hnA]
      have hh' := hh.ne'
      constructor
      · first | (simp; field_simp; ring) | (simp; field_simp) | simp
      · simp
    · rw [AmbrosioHalfStab_lineDeriv_A x₀ y₀ hw hw1 hh hh1 hin hA,
        AmbrosioHalfStab_lineDeriv_A x₀ y₀ hw hw1 hh hh1 hin hA]
      simp only [hField, if_pos hmax, if_pos hA]
      have hw' := hw.ne'
      constructor
      · simp
      · first | (simp; field_simp; ring) | (simp; field_simp) | simp
  · rw [AmbrosioHalf_field_zero x₀ y₀ hw hh hout.le, AmbrosioHalfStab_lineDeriv_far x₀ y₀ hw hh hout,
      AmbrosioHalfStab_lineDeriv_far x₀ y₀ hw hh hout]
    simp

/-- **Part B for the half turn.** -/
theorem AmbrosioHalfStab_conserved (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (halfField x₀ y₀ w h ∘ project)) φ) (x : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1, |AmbrosioHalfStab_H x₀ y₀ w h (φ t x) - AmbrosioHalfStab_H x₀ y₀ w h x| ≤
      2 * (2 * w * h * (1 / w + 1 / h)) * δ := by
  intro t ht
  have hK : 0 ≤ 2 * w * h * (1 / w + 1 / h) := by
    have := one_div_pos.2 hw; have := one_div_pos.2 hh; positivity
  have := AmbrosioHam_conserved hδ (AmbrosioHalfStab_lipschitz x₀ y₀ hw hh)
    ((halfField_measurable x₀ y₀ w h).comp measurable_project)
    (fun z => HalfField_hField_norm hw hh _) (AmbrosioHalfStab_ae_field x₀ y₀ hw hw1 hh hh1)
    hφ x t ht
  rwa [Real.coe_toNNReal _ hK] at this

end TwoThirds
