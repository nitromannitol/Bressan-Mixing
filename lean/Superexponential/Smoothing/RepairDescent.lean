import Superexponential.Smoothing.RepairQuarters
import Superexponential.Smoothing.RepairProjection

/-! # Transporting supported area-preserving rearrangements to the unit torus

Adapted from `lean/Bressan/RepairDescent.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal

def unitRoot : SquareCell := ⟨0,0,1,by norm_num⟩

private def repOne (x : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIoc 1 0 x : ℝ)

def representative (x : Torus) : ProductPlane := (repOne x.1,repOne x.2)

theorem representative_measurable : Measurable representative := by
  have h : Measurable repOne := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

theorem representative_mem (x : Torus) : representative x ∈ unitRoot.region :=
  ⟨((AddCircle.measurableEquivIoc 1 0) x.1).property,
   ((AddCircle.measurableEquivIoc 1 0) x.2).property⟩

theorem wrap_representative (x : Torus) : wrap (representative x) = x := by
  ext1
  · exact AddCircle.coe_equivIoc (a := (0:ℝ)) (p := (1:ℝ))
  · exact AddCircle.coe_equivIoc (a := (0:ℝ)) (p := (1:ℝ))

theorem representative_wrap {p : ProductPlane} (hp : p ∈ unitRoot.region) :
    representative (wrap p) = p := by
  ext1
  · exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1:ℝ)) (a := (0:ℝ)) hp.1)
  · exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1:ℝ)) (a := (0:ℝ)) hp.2)

theorem wrap_preserving : MeasurePreserving wrap (volume.restrict unitRoot.region) volume := by
  have h := (UnitAddCircle.measurePreserving_mk 0).prod (UnitAddCircle.measurePreserving_mk 0)
  rw [Measure.prod_restrict] at h
  exact h

theorem representative_preserving :
    MeasurePreserving representative volume (volume.restrict unitRoot.region) := by
  refine ⟨representative_measurable,?_⟩
  rw [← wrap_preserving.map_eq,Measure.map_map representative_measurable wrap_preserving.measurable]
  trans Measure.map id (volume.restrict unitRoot.region)
  · apply Measure.map_congr
    filter_upwards [ae_restrict_mem unitRoot.region_measurable] with p hp
    exact representative_wrap hp
  · exact Measure.map_id

private theorem appears_in_root {e : BoxMap} (hf : fixesOff e unitRoot.region)
    {p : ProductPlane} (hp : p ∈ unitRoot.region) : e p ∈ unitRoot.region := by
  change p ∈ e ⁻¹' unitRoot.region
  rwa [preimage_box hf]

private theorem fixes_inverse {e : BoxMap} {Q : Set ProductPlane} (h : fixesOff e Q) :
    fixesOff e.symm Q := by
  intro p hp
  exact e.injective (by rw [e.apply_symm_apply, h p hp])

/-- Endpoint induced on the physical torus by a rearrangement of the
fundamental square. This definition is independent of boundary null sets
because the square has a fixed half-open convention. -/
def descend (e : BoxMap) (hf : fixesOff e unitRoot.region) : Torus ≃ᵐ Torus where
  toFun x := wrap (e (representative x))
  invFun x := wrap (e.symm (representative x))
  left_inv x := by
    change wrap (e.symm (representative (wrap (e (representative x))))) = x
    rw [representative_wrap (appears_in_root hf (representative_mem _)),
                       e.symm_apply_apply,wrap_representative]
  right_inv x := by
    change wrap (e (representative (wrap (e.symm (representative x))))) = x
    rw [representative_wrap (appears_in_root (fixes_inverse hf) (representative_mem _)),
                        e.apply_symm_apply,wrap_representative]
  measurable_toFun := wrap_preserving.measurable.comp (e.measurable.comp representative_measurable)
  measurable_invFun := wrap_preserving.measurable.comp (e.symm.measurable.comp representative_measurable)

theorem descend_preserving {e : BoxMap} (he : MeasurePreserving e volume volume)
    (hf : fixesOff e unitRoot.region) : MeasurePreserving (descend e hf) volume volume := by
  have restrict : MeasurePreserving e (volume.restrict unitRoot.region) (volume.restrict unitRoot.region) := by
    refine ⟨e.measurable,Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply e.measurable hS, Measure.restrict_apply (e.measurable hS),
      Measure.restrict_apply hS]
    calc
      _ = volume (e ⁻¹' (S ∩ unitRoot.region)) := by rw [preimage_inter,preimage_box hf]
      _ = _ := he.measure_preimage_equiv _
  exact wrap_preserving.comp (restrict.comp representative_preserving)

/-- Area of each measurable color, tested on any measurable part of
the fundamental square, agrees exactly after taking the quotient. -/
theorem descend_color_area {e : BoxMap} (_he : MeasurePreserving e volume volume)
    (hf : fixesOff e unitRoot.region) (C : Set Torus) (D : Set ProductPlane)
    (hD : MeasurableSet D) (hsub : D ⊆ unitRoot.region) (hC : MeasurableSet C) :
    volume (descend e hf '' C ∩ representative ⁻¹' D) =
      volume (e '' (wrap ⁻¹' C) ∩ D) := by
  have hT : MeasurableSet (descend e hf '' C ∩ representative ⁻¹' D) :=
    ((descend e hf).measurableSet_image.mpr hC).inter (representative_measurable hD)
  rw [← wrap_preserving.measure_preimage hT.nullMeasurableSet,
      Measure.restrict_apply (wrap_preserving.measurable hT)]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨⟨z,hz,eq⟩,hd⟩,hp⟩
    have hpD : p ∈ D := (representative_wrap hp) ▸ (show representative (wrap p) ∈ D from hd)
    have pr : e (representative z) = p := by
      change wrap (e (representative z)) = wrap p at eq
      have t := congrArg representative eq
      rwa [representative_wrap (appears_in_root hf (representative_mem _)),representative_wrap hp] at t
    exact ⟨⟨representative z,show wrap (representative z) ∈ C by rwa [wrap_representative],pr⟩,hpD⟩
  · rintro ⟨⟨q,hq,eq⟩,hd⟩
    have hp := hsub hd
    have hqroot : q ∈ unitRoot.region := by
      rw [← preimage_box hf]
      change e q ∈ unitRoot.region
      rwa [eq]
    refine ⟨⟨⟨wrap q,hq,?_⟩,?_⟩,hp⟩
    · change wrap (e (representative (wrap q))) = wrap p
      rw [representative_wrap hqroot,eq]
    · change representative (wrap p) ∈ D
      rwa [representative_wrap hp]

end Superexponential.Smoothing.Repair
