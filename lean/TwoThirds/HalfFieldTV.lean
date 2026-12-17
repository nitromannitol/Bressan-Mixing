import TwoThirds.HalfField

/-!
# The total variation of the half turn field (tex 443)

`halfField_tv`: `|Dv|(𝕋²) ≤ 16 max(w, h)²`.

The test field `ψ` (Frobenius norm at most one) is paired with `v` in centered coordinates
(`HalfField_half_pairing`), and the change of variables `y = (w s₁, h s₂)` (`HalfFieldTV_scale_eq`) turns the integral
into `wh · 2k` times the square integral of `Superexponential.TurnSlices.tv_core_aux` at half-side
`1/2`, where `k = max(w/h, h/w) ≥ 1`. That integral is tested against the entries of `ψ` divided
by `k`, `kw/h` or `kh/w`, which keep the Frobenius norm at most one. So the integral is at most
`wh · 2k · 32 · (1/2)² = 16 wh k = 16 max(w², h²)`. The paper's count `8(w² + h²)` is sharper; the
card asks for `16 max(w, h)² = 16 × cost`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential Superexponential.TurnSlices Superexponential.Smoothing.FlowDivergence

/-- The change of variables `y = (w s₁, h s₂)`. -/
theorem HalfFieldTV_scale_eq {w h : ℝ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hw : 0 < w) (hh : 0 < h) :
    ∫ y, f y = w * h * ∫ s : ℝ × ℝ, f (w * s.1, h * s.2) := by
  have hwh : 0 < w * h := mul_pos hw hh
  have hd : LinearMap.det (lin2 w 0 0 h) = w * h := by rw [lin2_det]; ring
  have hdet : LinearMap.det (lin2 w 0 0 h) ≠ 0 := by rw [hd]; exact hwh.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ℝ × ℝ))) hdet
  have hc : Continuous (lin2 w 0 0 h) := LinearMap.continuous_of_finiteDimensional _
  have e := integral_map (μ := (volume : Measure (ℝ × ℝ))) hc.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [hmap, integral_smul_measure, hd, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 hwh), smul_eq_mul] at e
  have e2 : ∫ s, f (lin2 w 0 0 h s) = ∫ s : ℝ × ℝ, f (w * s.1, h * s.2) := by
    simp [lin2_apply]
  rw [← e2, ← e]
  field_simp

/-- A `C¹` function times a constant. -/
theorem HalfFieldTV_c1fun_const_mul {Φ D1 D2 : ℝ × ℝ → ℝ} (hΦ : C1Fun Φ D1 D2) (a : ℝ) :
    C1Fun (fun s => a * Φ s) (fun s => a * D1 s) (fun s => a * D2 s) where
  cont := continuous_const.mul hΦ.cont
  cont1 := continuous_const.mul hΦ.cont1
  cont2 := continuous_const.mul hΦ.cont2
  d1 := fun x y => (hΦ.d1 x y).const_mul a
  d2 := fun x y => (hΦ.d2 x y).const_mul a

theorem HalfFieldTV_sq_mul_le {a x : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : (a * x) ^ 2 ≤ x ^ 2 := by
  rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

/-- The total variation of the half turn field is at most `16 max(w, h)²`. -/
theorem halfField_tv (x₀ y₀ w h : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    totalVariation (halfField x₀ y₀ w h) ≤ ENNReal.ofReal (16 * max w h ^ 2) := by
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
  have hψ1 : ∀ i, ContDiff ℝ 1 (ψ i) := fun i => contDiff_one_of_infty (hψ i).1
  have hψd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ1 i).differentiable one_ne_zero
  have c0 := continuous_divergence (hψ1 0)
  have c1 := continuous_divergence (hψ1 1)
  have per : ∀ i p k, divergence (ψ i) (p + lattice k) = divergence (ψ i) p := fun i p k => by
    rw [divergence, divergence, fderiv_periodic_of_periodic (hψ i).2 p k]
  simp only [Fin.sum_univ_two]
  rw [HalfField_half_pairing x₀ y₀ w h hw hw1 hh hh1 c0 c1 (per 0) (per 1)]
  have ediv : ∀ i p, divergence (ψ i) p = fderiv ℝ (fun q => ψ i q 0) p e₀ +
      fderiv ℝ (fun q => ψ i q 1) p e₁ := fun i p => by
    rw [divergence_eq_columns, fderiv_proj (hψd i), fderiv_proj (hψd i)]
  set c : Plane := pl (x₀ + w / 2, y₀ + h / 2) with hc
  have cp := continuous_pl
  have hm : Measurable fun s : ℝ × ℝ => (hTB w h).indicator
      (fun s => -(4 * w * (s.2 / h)) * divergence (ψ 0) (c + pl s)) s +
      (hLR w h).indicator (fun s => 4 * h * (s.1 / w) * divergence (ψ 1) (c + pl s)) s :=
    (Measurable.indicator (by fun_prop : Continuous fun s : ℝ × ℝ =>
        -(4 * w * (s.2 / h)) * divergence (ψ 0) (c + pl s)).measurable
        (HalfField_measurableSet_hTB w h)).add
      (Measurable.indicator (by fun_prop : Continuous fun s : ℝ × ℝ =>
        4 * h * (s.1 / w) * divergence (ψ 1) (c + pl s)).measurable (HalfField_measurableSet_hLR w h))
  rw [HalfFieldTV_scale_eq hm hw hh]
  -- the factor `k = max(w/h, h/w) ≥ 1`
  set k := max (w / h) (h / w) with hk
  have hk1 : 1 ≤ k := by
    rcases le_total w h with e | e
    · exact ((one_le_div hw).2 e).trans (le_max_right _ _)
    · exact ((one_le_div hh).2 e).trans (le_max_left _ _)
  have hk0 : 0 < k := by linarith
  have hkw : w ≤ h * k := by
    have := mul_le_mul_of_nonneg_left (le_max_left (w / h) (h / w)) hh.le
    rw [show h * (w / h) = w by field_simp] at this; linarith
  have hkh : h ≤ w * k := by
    have := mul_le_mul_of_nonneg_left (le_max_right (w / h) (h / w)) hw.le
    rw [show w * (h / w) = h by field_simp] at this; linarith
  have a0 : 0 ≤ 1 / k := by positivity
  have a0' : 1 / k ≤ 1 := by rw [div_le_one hk0]; exact hk1
  have a1 : 0 ≤ w / (h * k) := by positivity
  have a1' : w / (h * k) ≤ 1 := by rw [div_le_one (by positivity)]; exact hkw
  have a2 : 0 ≤ h / (w * k) := by positivity
  have a2' : h / (w * k) ≤ 1 := by rw [div_le_one (by positivity)]; exact hkh
  -- the four entries, scaled
  have g : ∀ i j : Fin 2, ContDiff ℝ 1 (fun q => ψ i q j) := fun i j =>
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 i)
  have CR := HalfFieldTV_c1fun_const_mul (HalfField_c1fun_scale (c1fun_of_contDiff (g 0 0) c) w h) (1 / k)
  have CS := HalfFieldTV_c1fun_const_mul (HalfField_c1fun_scale (c1fun_of_contDiff (g 0 1) c) w h) (w / (h * k))
  have CP := HalfFieldTV_c1fun_const_mul (HalfField_c1fun_scale (c1fun_of_contDiff (g 1 0) c) w h) (h / (w * k))
  have CQ := HalfFieldTV_c1fun_const_mul (HalfField_c1fun_scale (c1fun_of_contDiff (g 1 1) c) w h) (1 / k)
  have hb' : ∀ s : ℝ × ℝ,
      (1 / k * ψ 0 (c + pl (w * s.1, h * s.2)) 0) ^ 2 +
      (w / (h * k) * ψ 0 (c + pl (w * s.1, h * s.2)) 1) ^ 2 +
      (h / (w * k) * ψ 1 (c + pl (w * s.1, h * s.2)) 0) ^ 2 +
      (1 / k * ψ 1 (c + pl (w * s.1, h * s.2)) 1) ^ 2 ≤ 1 := fun s => by
    have := hb (c + pl (w * s.1, h * s.2))
    simp only [Fin.sum_univ_two, norm_sq_plane] at this
    have := HalfFieldTV_sq_mul_le (x := ψ 0 (c + pl (w * s.1, h * s.2)) 0) a0 a0'
    have := HalfFieldTV_sq_mul_le (x := ψ 0 (c + pl (w * s.1, h * s.2)) 1) a1 a1'
    have := HalfFieldTV_sq_mul_le (x := ψ 1 (c + pl (w * s.1, h * s.2)) 0) a2 a2'
    have := HalfFieldTV_sq_mul_le (x := ψ 1 (c + pl (w * s.1, h * s.2)) 1) a0 a0'
    linarith
  have key := tv_core_aux CR CS CP CQ hb' (L := 1 / 2) (by norm_num)
  -- the integrand is `2k` times the square integrand
  have eq : ∫ s : ℝ × ℝ, ((hTB w h).indicator
      (fun s => -(4 * w * (s.2 / h)) * divergence (ψ 0) (c + pl s)) (w * s.1, h * s.2) +
      (hLR w h).indicator (fun s => 4 * h * (s.1 / w) * divergence (ψ 1) (c + pl s))
        (w * s.1, h * s.2)) =
      2 * k * ∫ s, ((TB (1 / 2)).indicator (fun y => -(2 * y.2) *
          (1 / k * (w * fderiv ℝ (fun q => ψ 0 q 0) (c + pl (w * y.1, h * y.2)) e₀) +
            w / (h * k) * (h * fderiv ℝ (fun q => ψ 0 q 1) (c + pl (w * y.1, h * y.2)) e₁))) s +
        (LR (1 / 2)).indicator (fun y => 2 * y.1 *
          (h / (w * k) * (w * fderiv ℝ (fun q => ψ 1 q 0) (c + pl (w * y.1, h * y.2)) e₀) +
            1 / k * (h * fderiv ℝ (fun q => ψ 1 q 1) (c + pl (w * y.1, h * y.2)) e₁))) s) := by
    rw [← integral_const_mul]
    congr 1
    funext s
    classical
    simp only [indicator_apply, HalfField_mem_hTB_scale hw hh, HalfField_mem_hLR_scale hw hh,
      mul_div_cancel_left₀ _ hw.ne', mul_div_cancel_left₀ _ hh.ne', ediv]
    have := hw.ne'
    have := hh.ne'
    have := hk0.ne'
    split_ifs <;> field_simp <;> ring
  rw [eq]
  have hmax : w * h * k ≤ max w h ^ 2 := by
    rw [hk, mul_max_of_nonneg _ _ (by positivity),
      show w * h * (w / h) = w ^ 2 by field_simp,
      show w * h * (h / w) = h ^ 2 by field_simp]
    have m1 := le_max_left w h
    have m2 := le_max_right w h
    exact max_le (by nlinarith) (by nlinarith)
  have hI := (le_abs_self _).trans key
  have hpos : 0 ≤ w * h * (2 * k) := by positivity
  calc w * h * (2 * k * _) = w * h * (2 * k) * _ := by ring
    _ ≤ w * h * (2 * k) * (32 * (1 / 2) ^ 2) := mul_le_mul_of_nonneg_left hI hpos
    _ = 16 * (w * h * k) := by ring
    _ ≤ 16 * max w h ^ 2 := by linarith

end TwoThirds
