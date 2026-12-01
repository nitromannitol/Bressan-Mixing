import Superexponential.Smoothing.ChordDisk
import Superexponential.Smoothing.RepairFlowColor

/-! # Uniform disk-density error under a torus area perturbation of stripes

Adapted from `lean/Bressan/ChordMixing.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace Superexponential.Smoothing.Chord
open Superexponential.Smoothing.Repair

/-- The stripe set given by the fractional vertical coordinate on the unit torus. -/
def quotientStripes (h : ℝ) : Set Torus :=
  {z | Bands.stripe (h/2) (AddCircle.measurableEquivIco 1 0 z.2 : ℝ)}

theorem measurable_quotientStripes (h : ℝ) : MeasurableSet (quotientStripes h) :=
  (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd))
    (measurable_stripe h)

/-- When the torus contains an integer number of periods, the Euclidean
preimage is literally the stripe set used in the finite parallel-band schedule. -/
theorem project_quotientStripes {M : ℕ} (hM : 0 < M) :
    project ⁻¹' quotientStripes (1/(M:ℝ)) = stripeSet (1/(M:ℝ)) := by
  ext p
  let h := 1/(M:ℝ)
  have mp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hh : 0 < h := one_div_pos.mpr mp
  change Bands.stripe (h/2) (AddCircle.equivIco 1 0 (QuotientAddGroup.mk (p 1)) : ℝ) ↔ Bands.stripe (h/2) (p 1)
  rw [AddCircle.coe_equivIco_mk_apply,div_one,mul_one]
  have t := Bands.band_periodic (y := Int.fract (p 1)) (show 0 < h/2 by linarith) (⌊p 1⌋*(M:ℤ))
  have eq : Int.fract (p 1)+2*(h/2)*((⌊p 1⌋*(M:ℤ):ℤ):ℝ) = p 1 := by
    push_cast
    dsimp [h]
    rw [Int.fract]
    field_simp
    ring
  rw [eq] at t
  exact t.symm

theorem plane_ball_area (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball p r) = Real.pi*r^2 := by
  unfold Measure.real
  rw [EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_nonneg]
  ring

/-- The global terminal area discrepancy on the quotient costs only η in
each disk, even for a disk crossing a side of the fundamental square. -/
theorem uniform_disk_density {M : ℕ} (hM : 0 < M) {r η : ℝ}
    (hr : 0 < r) (rsmall : r ≤ 1/2) (A : Set Torus) (hA : MeasurableSet A)
    (err : volume.real (quotientStripes (1/(M:ℝ)) ∆ A) ≤ η) (p : Plane) :
    |volume.real (Metric.ball p r ∩ project ⁻¹' A)/(Real.pi*r^2) - 1/2| ≤
      (1/(M:ℝ))/(2*Real.pi*r) + η/(Real.pi*r^2) := by
  let h := 1/(M:ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  let C := quotientStripes h
  let D := flatDisk (project p) r
  let K := Metric.ball p r
  have hmC := measurable_quotientStripes h
  have liftA : volume.real (K ∩ project ⁻¹' A) = volume.real (D ∩ A) :=
    congrArg ENNReal.toReal (lift_disk_measure A hA p rsmall)
  have liftC : volume.real (K ∩ stripeSet h) = volume.real (D ∩ C) := by
    have lift := congrArg ENNReal.toReal (lift_disk_measure C hmC p rsmall)
    change volume.real (K ∩ project ⁻¹' quotientStripes (1/(M:ℝ))) = _ at lift
    rwa [project_quotientStripes hM] at lift
  have ab := local_color_loss volume A C D
  have ba := local_color_loss volume C A D
  rw [symmDiff_comm A C] at ab
  change volume.real (C ∆ A) ≤ η at err
  have d := ideal_disk_discrepancy hh hr p
  rw [plane_ball_area p hr.le] at d
  change |volume.real (K ∩ stripeSet h) - _| ≤ _ at d
  rw [liftC] at d
  have bd : |volume.real (D ∩ A) - Real.pi*r^2/2| ≤ h*r/2 + η := by
    rw [abs_le] at d ⊢
    constructor <;> linarith [d.1,d.2]
  have pos : 0 < Real.pi*r^2 := by positivity
  change |volume.real (K ∩ project ⁻¹' A)/(Real.pi*r^2) - 1/2| ≤ h/(2*Real.pi*r) + η/(Real.pi*r^2)
  rw [liftA,show volume.real (D ∩ A)/(Real.pi*r^2) - 1/2 =
       (volume.real (D ∩ A)-Real.pi*r^2/2)/(Real.pi*r^2) by field_simp,
    abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact bd.trans_eq (by field_simp)

/-- Turning a uniform density estimate into both of Bressan's mixedness
inequalities uses the exact area of each disk and its two complementary colors. -/
theorem mixed_of_density_bound (A : Set Plane) (hA : MeasurableSet A) {κ r : ℝ}
    (hr : 0 < r) (bound : ∀ p : Plane,
      |volume.real (Metric.ball p r ∩ A)/(Real.pi*r^2) - 1/2| ≤ 1/2-κ) :
    mixed A κ r := by
  intro p
  let K := Metric.ball p r
  have pos : 0 < Real.pi*r^2 := by positivity
  have b := abs_le.mp (bound p)
  have lower : κ ≤ volume.real (K ∩ A)/(Real.pi*r^2) := by linarith [b.1]
  have upper : volume.real (K ∩ A)/(Real.pi*r^2) ≤ 1-κ := by linarith [b.2]
  have l := (le_div_iff₀ pos).mp lower
  have u := (div_le_iff₀ pos).mp upper
  have total := measureReal_inter_add_sdiff (μ := volume) (s := K) hA
    (measure_ball_lt_top (x := p) (r := r)).ne
  have area : volume.real K = Real.pi*r^2 := plane_ball_area p hr.le
  change κ * volume.real K ≤ volume.real (K ∩ A) ∧ κ * volume.real K ≤ volume.real (K \ A)
  rw [area] at total ⊢
  exact ⟨l,by linarith⟩

theorem quarter_mixed {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) (rsmall : r ≤ 1/2)
    (small : 1/(M:ℝ) ≤ r/8) (A : Set Torus) (hA : MeasurableSet A)
    (err : volume.real (quotientStripes (1/(M:ℝ)) ∆ A) ≤ (1/(M:ℝ))^2) :
    mixed (project ⁻¹' A) (1/4) r := by
  have mproject : Measurable project := by
    change Measurable (wrap ∘ planePair)
    have mw : Measurable wrap := (UnitAddCircle.measurePreserving_mk 0).measurable.prodMap
      (UnitAddCircle.measurePreserving_mk 0).measurable
    exact mw.comp Shear.coords.measurable
  apply mixed_of_density_bound _ (mproject hA) hr
  intro p
  apply (uniform_disk_density hM hr rsmall A hA err p).trans
  let h := 1/(M:ℝ)
  have hpos : 0 < h := by dsimp [h]; positivity
  change h ≤ r/8 at small
  have h2 : h^2 ≤ (r/8)^2 := pow_le_pow_left₀ hpos.le small _
  have den1 : 0 < 2*Real.pi*r := by positivity
  have den2 : 0 < Real.pi*r^2 := by positivity
  have t₁ : h/(2*Real.pi*r) ≤ 1/8 := (div_le_iff₀ den1).mpr (by nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hr])
  have t₂ : h^2/(Real.pi*r^2) ≤ 1/8 := (div_le_iff₀ den2).mpr (by nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) (sq_pos_of_pos hr)])
  change h/(2*Real.pi*r) + h^2/(Real.pi*r^2) ≤ _
  linarith

/-- Reversing the smooth approximation retains the sum of the exceptional
areas with factor one, because the two inverse images can disagree only
at points where the forward maps differ. -/
theorem inverse_color_error (W : Torus → Torus) (Y : Torus ≃ᵐ Torus) (C E : Set Torus)
    (agrees : ∀ x ∉ E, W x = Y x) :
    volume.real ((W ⁻¹' C) ∆ (Y.symm '' C)) ≤ volume.real E := by
  refine measureReal_mono ?_ (measure_ne_top volume E)
  intro x hx
  by_contra outside
  have eq : x ∈ W ⁻¹' C ↔ x ∈ Y.symm '' C := by
    change W x ∈ C ↔ x ∈ Y.symm '' C
    rw [agrees _ outside]
    constructor
    · intro h; exact ⟨Y x,h,Y.symm_apply_apply _⟩
    · rintro ⟨z,hz,rfl⟩; simpa using hz
  exact (Set.mem_symmDiff.mp hx).elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))

/-- The actual lifted time-one color of the reversed flow has the announced
density estimate, with the same η that bounded the forward endpoint exception. -/
theorem realized_uniform_density {M : ℕ} (hM : 0 < M) {r η : ℝ}
    (hr : 0 < r) (rsmall : r ≤ 1/2) (X : IncompressibleFlow) (W Y : Torus ≃ᵐ Torus)
    (exactWord : W ⁻¹' quotientHalfBand =ᵐ[volume] quotientStripes (1/(M:ℝ)))
    (comm : ∀ p, project (X.trajectory 1 p) = Y.symm (project p))
    (E : Set Torus) (agrees : ∀ x ∉ E, W x = Y x) (budget : volume.real E ≤ η)
    (p : Plane) :
    |volume.real (Metric.ball p r ∩ finalColor X)/(Real.pi*r^2) - 1/2| ≤
      (1/(M:ℝ))/(2*Real.pi*r) + η/(Real.pi*r^2) := by
  have err := (inverse_color_error W Y quotientHalfBand E agrees).trans budget
  rw [measureReal_congr (exactWord.symmDiff (ae_eq_refl _))] at err
  have target := uniform_disk_density hM hr rsmall (Y.symm '' quotientHalfBand)
    (Y.symm.measurableSet_image.mpr quotientHalfBand_measurable) err p
  have color := finalColor_eq_project_ae X Y.symm comm
  have area : volume.real (Metric.ball p r ∩ finalColor X) =
      volume.real (Metric.ball p r ∩ project ⁻¹' (Y.symm '' quotientHalfBand)) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [color] with q hq
    change (q ∈ Metric.ball p r ∧ q ∈ finalColor X) =
      (q ∈ Metric.ball p r ∧ q ∈ project ⁻¹' (Y.symm '' quotientHalfBand))
    rw [show (q ∈ finalColor X) = (q ∈ project ⁻¹' (Y.symm '' quotientHalfBand)) from hq]
  rwa [area]

end Superexponential.Smoothing.Chord
