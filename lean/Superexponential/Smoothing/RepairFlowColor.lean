import Superexponential.Smoothing.RepairProjection

/-! # Identifying the final color of an incompressible lifted flow

Adapted from `lean/Bressan/RepairFlowColor.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set Filter

/-- Bressan's prescribed strict horizontal half-band on the quotient. -/
def quotientHalfBand : Set Torus :=
  {x | (AddCircle.measurableEquivIco 1 0 x.2 : ℝ) ∈ Ioo 0 (1/2:ℝ)}

theorem quotientHalfBand_measurable : MeasurableSet quotientHalfBand :=
  (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd))
    measurableSet_Ioo

theorem project_preimage_halfBand : project ⁻¹' quotientHalfBand = halfBand := by
  ext p
  change ((AddCircle.equivIco 1 0 (QuotientAddGroup.mk (p 1)) : ℝ) ∈ Ioo 0 (1/2:ℝ)) ↔ _
  rw [AddCircle.coe_equivIco_mk_apply]
  simp [halfBand]

/-- The measure-preserving plane endpoint has full-measure range.  The
structure of the smooth flow in the statement requires no inverse field. -/
theorem trajectory_mem_range_ae (X : IncompressibleFlow) :
    ∀ᵐ p : Plane ∂volume, p ∈ range (X.trajectory 1) := by
  have hcont : Continuous (X.trajectory 1) :=
    X.smoothTrajectory.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,hK,eq⟩ := isSigmaCompact_range hcont
  have hm : MeasurableSet (range (X.trajectory 1)) := by
    rw [← eq]; exact MeasurableSet.iUnion (fun i => (hK i).isClosed.measurableSet)
  have mp := X.preservesArea 1 (by simp)
  have measure := mp.measure_preimage hm.compl.nullMeasurableSet
  have empty : X.trajectory 1 ⁻¹' (range (X.trajectory 1))ᶜ = ∅ := by
    ext p
    simp
  rw [empty,measure_empty] at measure
  exact ae_iff.mpr measure.symm

/-- A quotient endpoint that commutes with the projection determines the
lifted transported color up to a plane null set. -/
theorem finalColor_eq_project_ae (X : IncompressibleFlow) (g : Torus ≃ᵐ Torus)
    (comm : ∀ p, project (X.trajectory 1 p) = g (project p)) :
    finalColor X =ᵐ[volume] project ⁻¹' (g '' quotientHalfBand) := by
  filter_upwards [trajectory_mem_range_ae X] with p hp
  obtain ⟨q,rfl⟩ := hp
  apply propext
  constructor
  · rintro ⟨u,hu,eq⟩
    change project (X.trajectory 1 q) ∈ g '' quotientHalfBand
    rw [← eq,comm]
    exact ⟨project u,by change u ∈ project ⁻¹' quotientHalfBand; rwa [project_preimage_halfBand],rfl⟩
  · rintro ⟨z,hz,ze⟩
    have same : z = project q := g.injective (ze.trans (comm q))
    refine ⟨q,?_,rfl⟩
    rw [← project_preimage_halfBand]
    change project q ∈ quotientHalfBand
    rwa [← same]

/-- The two inequalities in every lifted open disk only depend on the
almost-everywhere class of the transported color. -/
theorem mixed_congr_ae {A D : Set Plane} (he : A =ᵐ[volume] D) (κ r : ℝ) :
    mixed A κ r ↔ mixed D κ r := by
  have point (p : Plane) : volume.real (Metric.ball p r ∩ A) = volume.real (Metric.ball p r ∩ D) ∧
      volume.real (Metric.ball p r \ A) = volume.real (Metric.ball p r \ D) := by
    constructor <;> apply congrArg ENNReal.toReal <;> apply measure_congr <;> filter_upwards [he] with q hq
    · change (q ∈ Metric.ball p r ∧ q ∈ A) = (q ∈ Metric.ball p r ∧ q ∈ D)
      rw [show (q ∈ A) = (q ∈ D) from hq]
    · change (q ∈ Metric.ball p r ∧ q ∉ A) = (q ∈ Metric.ball p r ∧ q ∉ D)
      rw [show (q ∈ A) = (q ∈ D) from hq]
  exact forall_congr' (fun p => by
    change (_ ≤ volume.real (Metric.ball p r ∩ A) ∧ _ ≤ volume.real (Metric.ball p r \ A)) ↔ _
    rw [(point p).1,(point p).2])

theorem mixed_finalColor_of_quotient (X : IncompressibleFlow) (g : Torus ≃ᵐ Torus)
    (comm : ∀ p, project (X.trajectory 1 p) = g (project p)) {κ r : ℝ}
    (hm : mixed (project ⁻¹' (g '' quotientHalfBand)) κ r) : mixed (finalColor X) κ r :=
  (mixed_congr_ae (finalColor_eq_project_ae X g comm) κ r).mpr hm

end Superexponential.Smoothing.Repair
