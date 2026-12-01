import Superexponential.Smoothing.RepairLift

/-! # Agreement of lifted and quotient disk tests at radii below one half

Adapted from `lean/Bressan/RepairProjection.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal

def planePair (p : Plane) : ℝ × ℝ := (p 0, p 1)
def project (p : Plane) : Torus := wrap (planePair p)

private theorem planePair_preserving : MeasurePreserving planePair volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem plane_dist (q p : Plane) : dist q p =
    Real.sqrt ((q 0-p 0)^2+(q 1-p 1)^2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (|q 0 - p 0|^2 + |q 1 - p 1|^2) = _
  rw [sq_abs,sq_abs]

/-- The covering map is isometric on each radius-`r` disk when `r<1/2`
in the sense required for transferring color areas. -/
theorem lift_disk_measure (A : Set Torus) (hA : MeasurableSet A) (p : Plane)
    {r : ℝ} (hr : r ≤ 1/2) :
    volume (Metric.ball p r ∩ project ⁻¹' A) = volume (flatDisk (project p) r ∩ A) := by
  let U := Ioc (p 0-1/2) (p 0-1/2+1)
  let V := Ioc (p 1-1/2) (p 1-1/2+1)
  let S := flatDisk (project p) r ∩ A
  have hS : MeasurableSet S := (measurable_flatDisk _ _).inter hA
  have mp : MeasurePreserving wrap ((volume.restrict U).prod (volume.restrict V)) volume :=
    (UnitAddCircle.measurePreserving_mk _).prod (UnitAddCircle.measurePreserving_mk _)
  have m := mp.measure_preimage hS.nullMeasurableSet
  rw [Measure.prod_restrict, Measure.restrict_apply (mp.measurable hS)] at m
  have mm : MeasurableSet ((wrap ⁻¹' S) ∩ (U ×ˢ V)) := (mp.measurable hS).inter
    (measurableSet_Ioc.prod measurableSet_Ioc)
  have lc := planePair_preserving.measure_preimage mm.nullMeasurableSet
  refine Eq.trans ?_ (lc.trans m)
  congr 1
  ext q
  have near (k : Fin 2) (hz : q k ∈ Ioc (p k-1/2) (p k-1/2+1)) :
      dist (q k : UnitAddCircle) (p k : UnitAddCircle) = |q k-p k| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
    rw [abs_one, abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have window (hq : q ∈ Metric.ball p r) (k : Fin 2) :
      q k ∈ Ioc (p k-1/2) (p k-1/2+1) := by
    have hcoord := (PiLp.dist_apply_le q p k).trans_lt hq
    rw [Real.dist_eq, abs_lt] at hcoord
    constructor <;> linarith [hcoord.1,hcoord.2]
  have isometry (h0 : q 0 ∈ U) (h1 : q 1 ∈ V) :
      project q ∈ flatDisk (project p) r ↔ q ∈ Metric.ball p r := by
    change Real.sqrt (dist (q 0 : UnitAddCircle) (p 0 : UnitAddCircle)^2 +
      dist (q 1 : UnitAddCircle) (p 1 : UnitAddCircle)^2) < r ↔ dist q p < r
    rw [near 0 h0,near 1 h1,sq_abs,sq_abs,plane_dist]
  constructor
  · rintro ⟨hd,ha⟩
    exact ⟨⟨(isometry (window hd 0) (window hd 1)).mpr hd,ha⟩,window hd 0,window hd 1⟩
  · rintro ⟨⟨hd,ha⟩,h0,h1⟩
    exact ⟨(isometry h0 h1).mp hd,ha⟩

/-- Apply the quotient-torus repair theorem to the exact lifted target. -/
theorem mixed_of_quotient_grid {h : ℝ} (hh : 0 < h) (hsmall : 2*h ≤ 1/2)
    (ideal actual : Set Torus) (ha : MeasurableSet actual)
    (herr : volume.real (symmDiff ideal actual) ≤ h^2/32)
    (grid : ∀ i j : ℤ, let Q := square (i*h) (j*h) h
      h^2/8 ≤ volume.real (Q ∩ ideal) ∧ h^2/8 ≤ volume.real (Q ∩ idealᶜ)) :
    mixed (project ⁻¹' actual) fraction (2*h) := by
  intro p
  obtain ⟨h1,h2⟩ := every_disk_of_grid hh ideal actual herr grid (project p)
  have hblue := congrArg ENNReal.toReal (lift_disk_measure actual ha p hsmall)
  have hwhite := congrArg ENNReal.toReal (lift_disk_measure actualᶜ ha.compl p hsmall)
  have hall := congrArg ENNReal.toReal (lift_disk_measure univ MeasurableSet.univ p hsmall)
  simp only [preimage_univ, inter_univ] at hall
  change (volume (Metric.ball p (2*h))).toReal = _ at hall
  change fraction * (volume (Metric.ball p (2*h))).toReal ≤ _ ∧
      fraction * (volume (Metric.ball p (2*h))).toReal ≤ _
  rw [hall, show fraction = 1/(64*Real.pi) from rfl, one_div, inv_mul_eq_div]
  exact ⟨h1.trans_eq hblue.symm, h2.trans_eq hwhite.symm⟩

end Superexponential.Smoothing.Repair
