import Bressan.Statement
import Bressan.ChordMixing
import Bressan.BandsTorus

/-! # Disks and stripes on the torus

A disk of radius `r ≤ 1/2` on the torus has area `π r²`; the stripes are measurable and the lower
half has area `1/2`; and, by the estimate along vertical chords, every disk `K` of radius
`2h < 1/4` satisfies `||K ∩ A_h| - |K|/2| ≤ h² = |K|/(4π)`, so `A_h` is `1/4`-mixed at scale `2h`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- Every point of the torus is the projection of a point of the plane. -/
theorem exists_project_eq_turns (c : TwoTorus) : ∃ p : Plane, Bressan.Repair.project p = c := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := c
  refine ⟨Bressan.Shear.coords.symm (a, b), ?_⟩
  change Bressan.Repair.wrap (Bressan.Shear.coords (Bressan.Shear.coords.symm (a, b))) = _
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

/-- For `h > 0` the stripes `A_h` are the stripes `quotientStripes h` of the library. -/
theorem stripes_eq_quotientStripes {h : ℝ} (hh : 0 < h) :
    stripes h = Bressan.Chord.quotientStripes h := by
  ext z
  change Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) < 1/2 ↔
    Bressan.Bands.stripe (h/2) (AddCircle.equivIco 1 0 z.2 : ℝ)
  rw [Bressan.Bands.stripe_fract (by linarith), show 2 * (h/2) = h by ring]

/-- A disk of radius `r ≤ 1/2` on the torus has area `π r²`. -/
theorem volume_disk (c : TwoTorus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    volume (disk c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  obtain ⟨p, rfl⟩ := exists_project_eq_turns c
  have e := Bressan.Repair.lift_disk_measure univ MeasurableSet.univ p hr'
  simp only [preimage_univ, inter_univ] at e
  change volume (Bressan.Repair.flatDisk _ r) = _
  rw [← e, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_nonneg,
    ENNReal.ofReal_pow hr, mul_comm]

/-- The stripes are measurable. -/
theorem measurableSet_stripes (h : ℝ) : MeasurableSet (stripes h) := by
  have m : Measurable fun z : TwoTorus => (AddCircle.equivIco 1 0 z.2 : ℝ) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd)
  exact measurableSet_lt (measurable_fract.comp (m.div_const h)) measurable_const

/-- The lower half of the torus has area `1/2`. -/
theorem volume_stripes_one : volume (stripes 1) = 1/2 := by
  let S : Set UnitAddCircle := {t | (AddCircle.equivIco 1 0 t : ℝ) < 1/2}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable)
      measurable_const
  have e : stripes 1 = univ ×ˢ S := by
    ext z
    change Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / 1) < 1/2 ↔
      z.1 ∈ univ ∧ (AddCircle.equivIco 1 0 z.2 : ℝ) < 1/2
    have hy := (AddCircle.equivIco 1 0 z.2).2
    rw [div_one, Int.fract_eq_self.mpr ⟨hy.1, by simpa using hy.2⟩]
    simp
  have mp := UnitAddCircle.measurePreserving_mk (-1/2)
  have v := mp.measure_preimage hS.nullMeasurableSet
  rw [Measure.restrict_apply (mp.measurable hS)] at v
  have pre : (QuotientAddGroup.mk ⁻¹' S : Set ℝ) ∩ Ioc (-1/2) (-1/2 + 1) = Ico 0 (1/2) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico, mem_setOf_eq, S]
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hx : 0 ≤ x
      · rw [Int.fract_eq_self.mpr ⟨hx, by linarith⟩] at h1
        exact ⟨hx, h1⟩
      · have fl : ⌊x⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [Int.fract, fl] at h1
        push_cast at h1
        linarith
    · rintro ⟨h1, h2⟩
      rw [Int.fract_eq_self.mpr ⟨h1, by linarith⟩]
      exact ⟨h2, by linarith, by linarith⟩
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul, ← v, pre,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

/-- The stripes of period `h` are `1/4`-mixed at scale `2h` when `h < 1/8192` and `1/h` is an
integer. -/
theorem stripes_mixed {h : ℝ} (h0 : 0 < h) (hsmall : h < 1/8192) (hn : ∃ n : ℕ, h = 1 / n) :
    Mixed (stripes h) (1/4) (2*h) := by
  obtain ⟨M, rfl⟩ := hn
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
  have hA := measurableSet_stripes (1/(M:ℝ))
  have err : volume.real (Bressan.Chord.quotientStripes (1/(M:ℝ)) ∆ stripes (1/(M:ℝ))) ≤ 0 := by
    rw [stripes_eq_quotientStripes h0, symmDiff_self]
    simp
  intro c
  obtain ⟨p, rfl⟩ := exists_project_eq_turns c
  set h := 1/(M:ℝ) with hdef
  have hr : 0 < 2*h := by positivity
  have rsmall : 2*h ≤ 1/2 := by linarith
  have dens := Bressan.Chord.uniform_disk_density hM hr rsmall (stripes h) hA err p
  have lift := congrArg ENNReal.toReal (Bressan.Repair.lift_disk_measure (stripes h) hA p rsmall)
  change volume.real (Metric.ball p (2*h) ∩ Bressan.Repair.project ⁻¹' stripes h) =
    volume.real (disk (Bressan.Repair.project p) (2*h) ∩ stripes h) at lift
  rw [lift, ← hdef] at dens
  have area : volume.real (disk (Bressan.Repair.project p) (2*h)) = Real.pi * (2*h)^2 := by
    unfold Measure.real
    rw [volume_disk _ hr.le rsmall, ENNReal.toReal_ofReal (by positivity)]
  have V0 : 0 < Real.pi * (2*h)^2 := by positivity
  have bound : h / (2*Real.pi*(2*h)) + 0 / (Real.pi*(2*h)^2) ≤ 1/4 := by
    rw [zero_div, add_zero, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have d := abs_le.mp (dens.trans bound)
  have lower : 1/4 ≤ volume.real (disk (Bressan.Repair.project p) (2*h) ∩ stripes h) /
      (Real.pi * (2*h)^2) := by linarith [d.1]
  have upper : volume.real (disk (Bressan.Repair.project p) (2*h) ∩ stripes h) /
      (Real.pi * (2*h)^2) ≤ 3/4 := by linarith [d.2]
  rw [area]
  exact ⟨(le_div_iff₀ V0).mp lower, by linarith [(div_le_iff₀ V0).mp upper]⟩

end Bressan.Turns
