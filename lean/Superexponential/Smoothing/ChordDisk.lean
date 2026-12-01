import Superexponential.Smoothing.ChordPrimitive

/-! # Integrating the stripe imbalance along the vertical chords of a disk

Adapted from `lean/Bressan/ChordDisk.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Interval Classical ENNReal
namespace Superexponential.Smoothing.Chord

def disk (a b r : ℝ) : Set (ℝ × ℝ) := {p | (p.1-a)^2+(p.2-b)^2 < r^2}

theorem disk_measurable (a b r : ℝ) : MeasurableSet (disk a b r) := by
  apply measurableSet_lt <;> fun_prop

private theorem bounds {t r : ℝ} (hr : 0 ≤ r) (ht : t^2 < r^2) : -r < t ∧ t < r := by
  simpa only [Real.sqrt_sq hr] using Real.sq_lt.mp ht

theorem disk_subset_box {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    disk a b r ⊆ Icc (a-r) (a+r) ×ˢ Icc (b-r) (b+r) := by
  intro p hp
  change (p.1-a)^2+(p.2-b)^2 < r^2 at hp
  have hx := bounds hr (show (p.1-a)^2 < r^2 by linarith [sq_nonneg (p.2-b)])
  have hy := bounds hr (show (p.2-b)^2 < r^2 by linarith [sq_nonneg (p.1-a)])
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

theorem disk_finite {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) : volume (disk a b r) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono (disk_subset_box hr a b))
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

private def span (a r x : ℝ) := Real.sqrt (r^2-(x-a)^2)
private def chord (a b r x : ℝ) := Ioo (b-span a r x) (b+span a r x)

theorem vertical_section (a b r x y : ℝ) :
    (x,y) ∈ disk a b r ↔ y ∈ chord a b r x := by
  change (x-a)^2+(y-b)^2 < r^2 ↔ b-span a r x < y ∧ y < b+span a r x
  rw [show (x-a)^2+(y-b)^2 < r^2 ↔ (y-b)^2 < r^2-(x-a)^2 by constructor <;> intro h <;> linarith,
    Real.sq_lt]
  unfold span
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

private theorem signed_norm (h y : ℝ) : ‖signed h y‖ ≤ 1 := by
  unfold signed
  split <;> norm_num

/-- Fubini along the actual circular cross-sections, including the two tangent lines. -/
theorem disk_integral {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (a b : ℝ) :
    |∫ p in disk a b r, signed h p.2| ≤ h*r/2 := by
  let D := disk a b r
  let f := D.indicator (fun p : ℝ × ℝ => signed h p.2)
  let I := Ioo (a-r) (a+r)
  have mf : MeasurableSet D := disk_measurable _ _ _
  have fi : Integrable f volume :=
    (integrable_indicator_iff mf).mpr ((integrableOn_const (s := D) (C := (1:ℝ)) (disk_finite hr.le a b)).mono'
      ((signed_measurable h).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun p => signed_norm h p.2)))
  have hsection (x : ℝ) : (fun y => f (x,y)) = (chord a b r x).indicator (signed h) := by
    funext y; simp only [f,Set.indicator_apply,D,vertical_section]
  have bound (x : ℝ) : ‖∫ y, f (x,y)‖ ≤ I.indicator (fun _ => h/4) x := by
    rw [hsection,integral_indicator (show MeasurableSet (chord a b r x) from measurableSet_Ioo)]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs]
      have le : b-span a r x ≤ b+span a r x := by unfold span; linarith [Real.sqrt_nonneg (r^2-(x-a)^2)]
      change |∫ y in Ioo _ _, signed h y| ≤ h/4
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le le]
      exact interval_discrepancy hh _ _
    · rw [Set.indicator_of_notMem hx]
      have nonpos : r^2-(x-a)^2 ≤ 0 := by
        by_contra! hp
        have ht := bounds hr.le (show (x-a)^2 < r^2 by linarith)
        exact hx ⟨by linarith [ht.1],by linarith [ht.2]⟩
      simp [chord,span,Real.sqrt_eq_zero_of_nonpos nonpos]
  have hb := MeasureTheory.norm_integral_le_of_norm_le
    ((integrableOn_const (C := h/4) (s := I) (μ := volume) measure_Ioo_lt_top.ne).integrable_indicator (show MeasurableSet I from measurableSet_Ioo))
    (Eventually.of_forall bound)
  rw [integral_indicator_const _ (show MeasurableSet I from measurableSet_Ioo)] at hb
  dsimp [I] at hb
  rw [Real.volume_real_Ioo_of_le (by linarith : a-r ≤ a+r)] at hb
  rw [← integral_indicator mf]
  change |∫ p, f p| ≤ _
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume by rfl,integral_prod _ fi]
  linarith

/-- The disk in Cartesian coordinates is exactly the Euclidean metric ball. -/
theorem plane_ball (p : Plane) (r : ℝ) (hr : 0 < r) :
    Metric.ball p r = Shear.coords ⁻¹' disk (p 0) (p 1) r := by
  ext q
  rw [Metric.mem_ball,dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change Real.sqrt (|q 0-p 0|^2+|q 1-p 1|^2) < r ↔ (q 0-p 0)^2+(q 1-p 1)^2 < r^2
  rw [sq_abs,sq_abs,Real.sqrt_lt' hr]

theorem ideal_disk_discrepancy {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (p : Plane) :
    |volume.real (Metric.ball p r ∩ stripeSet h) - volume.real (Metric.ball p r)/2| ≤ h*r/2 := by
  let D := disk (p 0) (p 1) r
  let S : Set (ℝ × ℝ) := {q | Bands.stripe (h/2) q.2}
  have mS : MeasurableSet S := measurable_snd (measurable_stripe h)
  have dfin := disk_finite hr.le (p 0) (p 1)
  have signed_eq : (fun q : ℝ × ℝ => signed h q.2) = fun q => S.indicator (fun _ => (1:ℝ)) q - 1/2 := by
    funext q
    by_cases hq : q ∈ S <;> simp [signed,Set.indicator_apply,S] at hq ⊢ <;> norm_num [hq]
  have ei : IntegrableOn (S.indicator (fun _ => (1:ℝ))) D :=
    (integrableOn_const (C := (1:ℝ)) dfin).indicator mS
  have integral_eq : (∫ q in D, signed h q.2) = volume.real (D ∩ S) - volume.real D/2 := by
    rw [signed_eq,integral_sub ei (integrableOn_const (C := (1/2:ℝ)) dfin),
      setIntegral_indicator mS,setIntegral_const,setIntegral_const]
    simp [smul_eq_mul]; ring
  have bb := disk_integral hh hr (p 0) (p 1)
  change |∫ q in D, signed h q.2| ≤ _ at bb
  rw [integral_eq] at bb
  rw [plane_ball p r hr]
  change |volume.real ((Shear.coords ⁻¹' D) ∩ (Shear.coords ⁻¹' S)) - _| ≤ _
  rw [← preimage_inter]
  change |(volume (Shear.coords ⁻¹' (D ∩ S))).toReal - (volume (Shear.coords ⁻¹' D)).toReal / 2| ≤ _
  rw [Shear.coords_preserves.measure_preimage_equiv,Shear.coords_preserves.measure_preimage_equiv]
  exact bb

end Superexponential.Smoothing.Chord
