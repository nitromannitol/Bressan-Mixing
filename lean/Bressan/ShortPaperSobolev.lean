import Bressan.Statement
import Bressan.TorusArea
import Bressan.SpeedConcurrent
import Bressan.AffineChart

/-! The stripe primitive and the two estimates for the dual Sobolev pairing. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval Topology symmDiff

namespace Bressan.ShortPaper

private def primitive (h y : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..y, Chord.signed h v) - h / 8

private theorem primitive_continuous (h : ℝ) : Continuous (primitive h) :=
  (intervalIntegral.continuous_primitive (Chord.signed_integrable h) 0).sub continuous_const

private theorem primitive_abs_le {h : ℝ} (hh : 0 < h) (y : ℝ) :
    |primitive h y| ≤ h / 8 := by
  have := Chord.primitive_bounds hh y
  unfold primitive
  exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩

private theorem signed_right (h y : ℝ) (hh : 0 < h) :
    ContinuousWithinAt (Chord.signed h) (Ici y) y := by
  let a := h / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : y < ((⌊y / a⌋ : ℤ) + 1 : ℝ) * a := by
    rw [← div_lt_iff₀ ha]
    exact Int.lt_floor_add_one _
  apply (continuousWithinAt_const (b := Chord.signed h y)).congr_of_eventuallyEq _ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with z hz hzy
  have hzfloor : ⌊z / a⌋ = ⌊y / a⌋ :=
    Int.floor_eq_iff.mpr ⟨(Int.floor_le (y / a)).trans (div_le_div_of_nonneg_right hzy ha.le),
      (div_lt_iff₀ ha).mpr hz⟩
  unfold Chord.signed Bands.stripe
  dsimp [a] at hzfloor
  rw [hzfloor]

private theorem primitive_deriv {h : ℝ} (hh : 0 < h) (y : ℝ) :
    HasDerivWithinAt (primitive h) (Chord.signed h y) (Ioi y) y := by
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    (Chord.signed_integrable h 0 y) (s := Ici y) (t := Ioi y)
    (Chord.signed_measurable h).stronglyMeasurable.stronglyMeasurableAtFilter
    ((signed_right h y hh).mono Ioi_subset_Ici_self)).sub_const (h / 8)).mono Ioi_subset_Ici_self

private theorem primitive_one {M : ℕ} (hM : 0 < M) :
    primitive (1 / (M : ℝ)) 1 = primitive (1 / (M : ℝ)) 0 := by
  let h := 1 / (M : ℝ)
  have hpos : 0 < h := by dsimp [h]; positivity
  have hper : (∫ y in (0 : ℝ)..h, Chord.signed h y) = 0 := by
    rw [Chord.primitive_one_period hpos _ hpos.le le_rfl, sub_self, min_eq_right hpos.le, zero_div]
  have eq : (M : ℤ) • h = 1 := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    dsimp [h]
    field_simp
  have hp := (Chord.signed_periodic h hpos).intervalIntegral_add_zsmul_eq
    (M : ℤ) 0 (Chord.signed_integrable h)
  unfold primitive
  rw [intervalIntegral.integral_same, sub_left_inj]
  simpa only [zero_add, hper, smul_zero, eq, intervalIntegral.integral_same] using hp

private theorem integration_by_parts {M : ℕ} (hM : 0 < M) {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (hends : f 1 = f 0) :
    (∫ y in (0 : ℝ)..1, Chord.signed (1 / (M : ℝ)) y * f y) =
      -(∫ y in (0 : ℝ)..1, primitive (1 / (M : ℝ)) y * f' y) := by
  let h := 1 / (M : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    fc.continuousOn (primitive_continuous h).continuousOn
    (fun y _ => (hf y).hasDerivWithinAt) (fun y _ => primitive_deriv hh y)
    (hf'.intervalIntegrable 0 1) (Chord.signed_integrable h 0 1)
  change (∫ y in (0 : ℝ)..1, f y * Chord.signed h y) =
    f 1 * primitive h 1 - f 0 * primitive h 0 - ∫ y in (0 : ℝ)..1, f' y * primitive h y at eq
  rw [hends, primitive_one hM, sub_self, zero_sub] at eq
  simpa only [mul_comm] using eq

private theorem partial_continuous {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    Continuous (coordinateDerivative g i) :=
  ((hg.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)

private theorem abs_integral_mul_le {μ : Measure Plane} {u v : Plane → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ p, u p * v p ∂μ| ≤ Real.sqrt (∫ p, u p ^ 2 ∂μ) * Real.sqrt (∫ p, v p ^ 2 ∂μ) := by
  refine abs_integral_le_integral_abs.trans ?_
  simp_rw [abs_mul, ← Real.norm_eq_abs]
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hc
    (show MemLp u (ENNReal.ofReal 2) μ by simpa using hu)
    (show MemLp v (ENNReal.ofReal 2) μ by simpa using hv)
  simpa [Real.sqrt_eq_rpow, Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using h

private theorem cell_integral_prod {f : Plane → ℝ} (hf : IntegrableOn f unitCell) :
    (∫ p in unitCell, f p) =
      ∫ x in Ico (0 : ℝ) 1, ∫ y in Ico (0 : ℝ) 1, f (Shear.coords.symm (x, y)) := by
  let S := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hs : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ico
  rw [TorusArea.unitCell_eq] at hf ⊢
  have eq := Shear.coords_preserves.setIntegral_preimage_emb Shear.coords.measurableEmbedding
    (fun q => f (Shear.coords.symm q)) S
  simp only [MeasurableEquiv.symm_apply_apply] at eq
  change (∫ p in Shear.coords ⁻¹' S, f p) = _
  rw [eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ (by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have mp := Shear.coords_preserves.restrict_preimage hs
    apply (mp.integrable_comp_emb Shear.coords.measurableEmbedding).mp
    simpa [Function.comp_def, S, IntegrableOn] using hf)

private theorem continuousOnCell_memLp {f : Plane → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict unitCell) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (Speed.integrableOn_unitCell (hf.pow 2))

private theorem column_deriv {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (x y : ℝ) :
    HasDerivAt (fun z => g (Shear.coords.symm (x, z)))
      (coordinateDerivative g 1 (Shear.coords.symm (x, y))) y := by
  have h : HasDerivAt (fun z : ℝ => Shear.coords.symm (x, z))
      (EuclideanSpace.single 1 (1 : ℝ)) y := by
    have eq : (fun z : ℝ => Shear.coords.symm (x, z)) =
        fun z => EuclideanSpace.single (0 : Fin 2) x + z • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext z
      ext i
      fin_cases i <;> simp [Shear.coords]
    rw [eq]
    simpa only [id_eq, zero_add, one_smul, Pi.add_def] using
      (hasDerivAt_const y (EuclideanSpace.single (0 : Fin 2) x)).add
        ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt y h

private theorem column_endpoint {g : Plane → ℝ}
    (hg : ∀ p k, g (p + lattice k) = g p) (x : ℝ) :
    g (Shear.coords.symm (x, 1)) = g (Shear.coords.symm (x, 0)) := by
  let k : Fin 2 → ℤ := fun i => if i = 1 then 1 else 0
  have eq : Shear.coords.symm (x, (1 : ℝ)) = Shear.coords.symm (x, (0 : ℝ)) + lattice k := by
    ext i
    fin_cases i <;> simp [Shear.coords, lattice, k]
  rw [eq, hg]

private theorem stripe_pairing_eq {M : ℕ} (hM : 0 < M) {g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (per : ∀ p k, g (p + lattice k) = g p) :
    pairing (lowerStripes (1 / (M : ℝ))) g =
      -(∫ p in unitCell, primitive (1 / (M : ℝ)) (p 1) * coordinateDerivative g 1 p) := by
  let h := 1 / (M : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have sc (p : Plane) :
      (lowerStripes h).indicator (fun _ => (1 : ℝ)) p - 1 / 2 = Chord.signed h (p 1) := by
    have eq : p ∈ lowerStripes h ↔ Bands.stripe (h / 2) (p 1) := by
      change Int.fract (p 1 / h) < 1 / 2 ↔ Even ⌊p 1 / (h / 2)⌋
      rw [TorusArea.fract_lt_half_iff]
      field_simp
    by_cases hp : p ∈ lowerStripes h <;> norm_num [Chord.signed, hp, ← eq]
  simp only [pairing, ← show h = 1 / (M : ℝ) from rfl, sc]
  have hi : IntegrableOn (fun p : Plane => Chord.signed h (p 1) * g p) unitCell := by
    refine (Speed.integrableOn_unitCell (hg.continuous.norm)).mono'
      (((Chord.signed_measurable h).comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable).mul
        hg.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    have hn : ‖Chord.signed h (p 1)‖ ≤ 1 := by unfold Chord.signed; split <;> norm_num
    simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (g p))
  have cp : Continuous (fun p : Plane => primitive h (p 1)) :=
    (primitive_continuous h).comp (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hi₂ : IntegrableOn (fun p => primitive h (p 1) * coordinateDerivative g 1 p) unitCell :=
    Speed.integrableOn_unitCell (cp.mul (partial_continuous hg 1))
  rw [cell_integral_prod hi, cell_integral_prod hi₂]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [show ∀ x y : ℝ, Shear.coords.symm (x, y) 1 = y from fun _ _ => rfl]
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  exact integration_by_parts hM (column_deriv hg x)
    ((partial_continuous hg 1).comp
      (AffineRect.coord.symm.continuous.comp (continuous_const.prodMk continuous_id))) (column_endpoint per x)

private theorem testNorm_bound {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) :
    (Real.sqrt (∫ p in unitCell, g p ^ 2) ≤ testNorm g) ∧
    (Real.sqrt (∫ p in unitCell, coordinateDerivative g 1 p ^ 2) ≤ testNorm g) := by
  have i₀ := Speed.integrableOn_unitCell ((partial_continuous hg 0).pow 2)
  have i₁ := Speed.integrableOn_unitCell ((partial_continuous hg 1).pow 2)
  have ig := Speed.integrableOn_unitCell (hg.continuous.pow 2)
  have it := ig.add (i₀.add i₁)
  unfold testNorm
  simp only [Fin.sum_univ_two]
  constructor
  · apply Real.sqrt_le_sqrt
    apply integral_mono ig it
    intro p
    change g p ^ 2 ≤ g p ^ 2 + (coordinateDerivative g 0 p ^ 2 + coordinateDerivative g 1 p ^ 2)
    linarith [sq_nonneg (coordinateDerivative g 0 p), sq_nonneg (coordinateDerivative g 1 p)]
  · apply Real.sqrt_le_sqrt
    apply integral_mono i₁ it
    intro p
    change coordinateDerivative g 1 p ^ 2 ≤
      g p ^ 2 + (coordinateDerivative g 0 p ^ 2 + coordinateDerivative g 1 p ^ 2)
    linarith [sq_nonneg (g p), sq_nonneg (coordinateDerivative g 0 p)]

private theorem cell_volume_one : volume.real unitCell = 1 := by
  have e := TorusArea.cell_volume (T := Set.univ)
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set Repair.Torus))
  simp only [preimage_univ, univ_inter] at e
  rw [measureReal_def, e]
  change ((volume : Measure Repair.Torus) Set.univ).toReal = 1
  rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod,
    UnitAddCircle.measure_univ, one_mul, ENNReal.toReal_one]

private theorem stripe_pairing_bound {M : ℕ} (hM : 0 < M) {g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (per : ∀ p k, g (p + lattice k) = g p) :
    |pairing (lowerStripes (1 / (M : ℝ))) g| ≤ (1 / (M : ℝ)) / 8 * testNorm g := by
  let h := 1 / (M : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  let f : Plane → ℝ := fun p => primitive h (p 1)
  have fc : Continuous f := (primitive_continuous h).comp (EuclideanSpace.proj (1 : Fin 2)).continuous
  have fsq : (∫ p in unitCell, f p ^ 2) ≤ (h / 8) ^ 2 := by
    calc
      _ ≤ ∫ _ : Plane in unitCell, (h / 8) ^ 2 := by
        apply integral_mono (Speed.integrableOn_unitCell (fc.pow 2))
          (Speed.integrableOn_unitCell continuous_const)
        intro p
        change f p ^ 2 ≤ (h / 8) ^ 2
        have hb : |f p| ≤ h / 8 := primitive_abs_le hh (p 1)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by rw [setIntegral_const, cell_volume_one, one_smul]
  rw [stripe_pairing_eq hM hg per, abs_neg]
  exact (abs_integral_mul_le (continuousOnCell_memLp fc)
    (continuousOnCell_memLp (partial_continuous hg 1))).trans
    (mul_le_mul ((Real.sqrt_le_sqrt fsq).trans_eq (Real.sqrt_sq (by positivity)))
      (testNorm_bound hg).2 (Real.sqrt_nonneg _) (by positivity))

private theorem pairing_sub_bound {E A : Set Plane} {g : Plane → ℝ}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hg : ContDiff ℝ ∞ g) :
    |pairing E g - pairing A g| ≤ Real.sqrt (volume.real ((E ∆ A) ∩ unitCell)) * testNorm g := by
  let χ (S : Set Plane) := S.indicator (fun _ => (1 : ℝ))
  let μ := volume.restrict unitCell
  let d := fun p => χ E p - χ A p
  have dm : Measurable d := (measurable_const.indicator hE).sub (measurable_const.indicator hA)
  have dsq : (fun p => d p ^ 2) = (E ∆ A).indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases he : p ∈ E <;> by_cases ha : p ∈ A <;>
      norm_num [d, χ, he, ha, symmDiff_def]
  have d₂ : MemLp d 2 μ := by
    apply (memLp_two_iff_integrable_sq dm.aestronglyMeasurable).2
    rw [dsq]
    exact (Speed.integrableOn_unitCell (f := fun _ => (1 : ℝ)) continuous_const).indicator
      (hE.symmDiff hA)
  have integrable_pair (S : Set Plane) (hS : MeasurableSet S) :
      IntegrableOn (fun p => (χ S p - 1 / 2) * g p) unitCell := by
    refine (Speed.integrableOn_unitCell (hg.continuous.norm)).mono'
      (((measurable_const.indicator hS).sub measurable_const).mul
        hg.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    have hn : ‖χ S p - 1 / 2‖ ≤ 1 := by
      by_cases hp : p ∈ S <;> norm_num [χ, hp, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (g p))
  have diff : pairing E g - pairing A g = ∫ p, d p * g p ∂μ := by
    unfold pairing
    rw [← integral_sub (integrable_pair E hE) (integrable_pair A hA)]
    apply integral_congr_ae
    filter_upwards [] with p
    change (χ E p - 1 / 2) * g p - (χ A p - 1 / 2) * g p = _
    unfold d
    ring
  have area : (∫ p, d p ^ 2 ∂μ) = volume.real ((E ∆ A) ∩ unitCell) := by
    rw [dsq, integral_indicator_const _ (hE.symmDiff hA), Measure.real,
      Measure.restrict_apply (hE.symmDiff hA)]
    simp [measureReal_def]
  rw [diff]
  exact (abs_integral_mul_le d₂ (continuousOnCell_memLp hg.continuous)).trans (by
    rw [area]
    exact mul_le_mul_of_nonneg_left (testNorm_bound hg).1 (Real.sqrt_nonneg _))

/-- A band approximation with area error at most the square of the period controls the
dual Sobolev estimate for every smooth periodic test function. -/
theorem band_pairing_bound {M : ℕ} (hM : 0 < M) {E : Set Plane} (hE : MeasurableSet E)
    (err : volume.real ((E ∆ lowerStripes (1 / (M : ℝ))) ∩ unitCell) ≤ (1 / (M : ℝ)) ^ 2)
    {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (per : ∀ p k, g (p + lattice k) = g p) :
    |pairing E g| ≤ (9 / 8) * (1 / (M : ℝ)) * testNorm g := by
  let h := 1 / (M : ℝ)
  let A := lowerStripes h
  have hh : 0 < h := by dsimp [h]; positivity
  have hA : MeasurableSet A := by
    rw [show A = lowerStripes (1 / (M : ℝ)) from rfl, TorusArea.lowerStripes_eq hM]
    exact TorusArea.project_measurable (Chord.measurable_quotientStripes _)
  have d := pairing_sub_bound hE hA hg
  have ds := (Real.sqrt_le_sqrt err).trans_eq (Real.sqrt_sq hh.le)
  have H := Real.sqrt_nonneg (∫ p in unitCell, g p ^ 2 +
    ∑ i : Fin 2, coordinateDerivative g i p ^ 2)
  calc
    |pairing E g| ≤ |pairing E g - pairing A g| + |pairing A g| := by
      simpa only [sub_add_cancel] using abs_add_le (pairing E g - pairing A g) (pairing A g)
    _ ≤ h * testNorm g + (h / 8) * testNorm g :=
      add_le_add (d.trans (mul_le_mul_of_nonneg_right ds H)) (stripe_pairing_bound hM hg per)
    _ = _ := by dsimp [h]; ring

theorem pairing_congr_ae {E A : Set Plane} (h : E =ᵐ[volume] A) (g : Plane → ℝ) :
    pairing E g = pairing A g := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with p hp
  have hp : p ∈ E ↔ p ∈ A := Iff.of_eq hp
  change (E.indicator (fun _ => (1 : ℝ)) p - 1 / 2) * g p =
    (A.indicator (fun _ => (1 : ℝ)) p - 1 / 2) * g p
  by_cases he : p ∈ E
  · have ha := hp.mp he
    simp [he, ha]
  · have ha : p ∉ A := fun ha => he (hp.mpr ha)
    simp [he, ha]

end Bressan.ShortPaper
