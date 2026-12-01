import Superexponential.Smoothing.ChordMixing
import Superexponential.Smoothing.RepairFlowColor

/-! # Areas on the torus and their lifts to the unit cell

The formal statements measure a `ℤ²`-periodic set of the plane by the area of its part in the unit
cell `[0,1)²`. The constructions work with measurable sets of the torus `(ℝ/ℤ)²`. This file
converts between the two descriptions of the stripes and of the blue set at time one.

Adapted from `lean/Bressan/TorusArea.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff ContDiff
namespace Superexponential.Smoothing.TorusArea
open Superexponential.Smoothing.Repair Superexponential.Smoothing.Chord

/-- The part in the unit cell of the lift of a measurable set of the torus has the area of that
set. -/
theorem cell_volume {T : Set Torus} (hT : MeasurableSet T) :
    volume (project ⁻¹' T ∩ unitCell) = volume T := by
  let I := Ico (0:ℝ) 1
  have cell : unitCell = Shear.coords ⁻¹' (I ×ˢ I) := by
    ext p
    change (∀ i : Fin 2, p i ∈ I) ↔ p 0 ∈ I ∧ p 1 ∈ I
    exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by fin_cases i <;> tauto⟩
  have mp := (UnitAddCircle.measurePreserving_mk 0).prod (UnitAddCircle.measurePreserving_mk 0)
  have hw : Measurable wrap := mp.measurable
  have proj : project ⁻¹' T = Shear.coords ⁻¹' (wrap ⁻¹' T) := rfl
  have hI : (volume.restrict I : Measure ℝ) = volume.restrict (Ioc (0:ℝ) (0+1)) := by
    rw [zero_add]; exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [proj, cell, ← preimage_inter, Shear.coords_preserves.measure_preimage_equiv,
    ← Measure.restrict_apply (hw hT), Measure.volume_eq_prod, ← Measure.prod_restrict, hI]
  exact mp.measure_preimage hT.nullMeasurableSet

theorem unitCell_eq : unitCell = Shear.coords ⁻¹' (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) := by
  ext p
  change (∀ i : Fin 2, p i ∈ Ico (0:ℝ) 1) ↔ p 0 ∈ Ico (0:ℝ) 1 ∧ p 1 ∈ Ico (0:ℝ) 1
  exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by fin_cases i <;> tauto⟩

theorem unitCell_measurable : MeasurableSet unitCell := by
  rw [unitCell_eq]
  exact Shear.coords.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem project_measurable : Measurable project :=
  ((UnitAddCircle.measurePreserving_mk 0).prod
    (UnitAddCircle.measurePreserving_mk 0)).measurable.comp Shear.coords.measurable

/-- The projection from the unit cell to the torus preserves area. -/
theorem project_preserving : MeasurePreserving project (volume.restrict unitCell) volume := by
  refine ⟨project_measurable, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply project_measurable hT, Measure.restrict_apply (project_measurable hT),
    cell_volume hT]

/-- The horizontal lines `y ∈ dℤ` have area zero. -/
theorem lines_null {d : ℝ} (hd : d ≠ 0) :
    volume {p : Plane | Int.fract (p 1 / d) = 0} = 0 := by
  have sub : {y : ℝ | Int.fract (y / d) = 0} ⊆ range (fun k : ℤ => (k:ℝ) * d) := by
    intro y hy
    refine ⟨⌊y / d⌋, ?_⟩
    have e : y / d = ⌊y / d⌋ := by
      have := Int.self_sub_floor (y / d)
      rw [hy] at this
      linarith
    change (⌊y / d⌋:ℝ) * d = y
    rw [← e]; field_simp
  have hS : volume {y : ℝ | Int.fract (y / d) = 0} = 0 :=
    measure_mono_null sub ((countable_range _).measure_zero _)
  have eq : {p : Plane | Int.fract (p 1 / d) = 0} =
      Shear.coords ⁻¹' (univ ×ˢ {y : ℝ | Int.fract (y / d) = 0}) := by
    ext p; simp [Shear.coords]
  rw [eq, Shear.coords_preserves.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, hS, mul_zero]

theorem fract_lt_half_iff (u : ℝ) : Int.fract u < 1/2 ↔ Even ⌊2*u⌋ := by
  have e : 2*u = 2*Int.fract u + ((2*⌊u⌋:ℤ):ℝ) := by push_cast; rw [Int.fract]; ring
  rw [e, Int.floor_add_intCast]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  by_cases h : Int.fract u < 1/2
  · have : ⌊2*Int.fract u⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [this, h, true_iff, Int.even_iff]
    omega
  · have : ⌊2*Int.fract u⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [this, h, false_iff, Int.even_iff]
    omega

/-- The lower stripes of period `1/M` are the lift of the stripes of the torus. -/
theorem lowerStripes_eq {M : ℕ} (hM : 0 < M) :
    lowerStripes (1/(M:ℝ)) = project ⁻¹' quotientStripes (1/(M:ℝ)) := by
  rw [project_quotientStripes hM]
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  ext p
  change Int.fract (p 1 / (1/(M:ℝ))) < 1/2 ↔ Even ⌊p 1 / ((1/(M:ℝ))/2)⌋
  rw [fract_lt_half_iff, show p 1 / ((1/(M:ℝ))/2) = 2 * (p 1 / (1/(M:ℝ))) by
    field_simp]

/-- The open and the half-open stripes differ by a set of area zero. -/
theorem stripes_ae_eq {d : ℝ} (hd : d ≠ 0) : stripes d =ᵐ[volume] lowerStripes d := by
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (measure_empty (μ := volume))
    rintro p ⟨hs, hl⟩
    exact hl hs.2
  · apply measure_mono_null _ (lines_null hd)
    rintro p ⟨hl, hs⟩
    change Int.fract (p 1 / d) = 0
    change Int.fract (p 1 / d) < 1/2 at hl
    have h0 := Int.fract_nonneg (p 1 / d)
    by_contra hne
    exact hs ⟨lt_of_le_of_ne h0 (Ne.symm hne), hl⟩

theorem halfBand_eq_stripes : halfBand = stripes 1 := by
  ext p; simp [halfBand, stripes]

/-- A differentiable map sends sets that agree up to area zero to sets that agree up to area
zero. -/
theorem image_ae_eq {f : Plane → Plane} (hf : Differentiable ℝ f) {s t : Set Plane}
    (h : s =ᵐ[volume] t) : f '' s =ᵐ[volume] f '' t := by
  rw [ae_eq_set] at h ⊢
  have key (a b : Set Plane) (hab : volume (a \ b) = 0) : volume (f '' a \ f '' b) = 0 :=
    measure_mono_null (by rintro _ ⟨⟨x, hx, e⟩, hy⟩; exact ⟨x, ⟨hx, fun ht => hy ⟨x, ht, e⟩⟩, e⟩)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn hab)
  exact ⟨key s t h.1, key t s h.2⟩

/-- If the blue set at time one agrees, up to a set of area zero, with the lift of a measurable set
`A` of the torus, then the area in the unit cell between its image and the lifted stripes of period
`1/M` is the area on the torus between `A` and the stripes, for both descriptions of the stripes. -/
theorem cell_error {M : ℕ} (hM : 0 < M) (X : IncompressibleFlow) (A : Set Torus)
    (hA : MeasurableSet A) (hX : finalColor X =ᵐ[volume] project ⁻¹' A) :
    volume.real (((X.trajectory 1 '' stripes 1) ∆ stripes (1/(M:ℝ))) ∩ unitCell) =
        volume.real (A ∆ quotientStripes (1/(M:ℝ))) ∧
      volume.real (((X.trajectory 1 '' lowerStripes 1) ∆ lowerStripes (1/(M:ℝ))) ∩ unitCell) =
        volume.real (A ∆ quotientStripes (1/(M:ℝ))) := by
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  have hd : (1/(M:ℝ)) ≠ 0 := (one_div_pos.mpr mp).ne'
  set Q := quotientStripes (1/(M:ℝ))
  have hQ : MeasurableSet Q := measurable_quotientStripes _
  have diff : Differentiable ℝ (X.trajectory 1) :=
    (X.smoothTrajectory.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => ((1:ℝ),p)))).differentiable (by decide)
  have lift : volume.real (((project ⁻¹' A) ∆ (project ⁻¹' Q)) ∩ unitCell) = volume.real (A ∆ Q) := by
    rw [← preimage_symmDiff]
    exact congrArg ENNReal.toReal (cell_volume (hA.symmDiff hQ))
  have upper : X.trajectory 1 '' stripes 1 =ᵐ[volume] project ⁻¹' A := by
    rw [← halfBand_eq_stripes]; exact hX
  have lower : X.trajectory 1 '' lowerStripes 1 =ᵐ[volume] project ⁻¹' A :=
    (image_ae_eq diff (stripes_ae_eq one_ne_zero).symm).trans upper
  have target : stripes (1/(M:ℝ)) =ᵐ[volume] project ⁻¹' Q := by
    rw [← lowerStripes_eq hM]; exact stripes_ae_eq hd
  constructor
  · rw [← lift]
    exact measureReal_congr ((upper.symmDiff target).inter (ae_eq_refl _))
  · rw [← lift, lowerStripes_eq hM]
    exact measureReal_congr ((lower.symmDiff (ae_eq_refl _)).inter (ae_eq_refl _))

private theorem half_iff_stripe {y : ℝ} (hmem : y ∈ Ico (0:ℝ) (0+1)) (hne : y ≠ 0) :
    y ∈ Ioo (0:ℝ) (1/2) ↔ Bands.stripe ((1:ℝ)/2) y := by
  have pos : 0 < y := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  have lt1 : y < 1 := by simpa using hmem.2
  unfold Bands.stripe
  rw [show y / (1/2) = 2 * y by field_simp, ← fract_lt_half_iff,
    Int.fract_eq_self.mpr ⟨pos.le, lt1⟩]
  exact ⟨fun h => h.2, fun h => ⟨pos, h⟩⟩

/-- The open and the half-open lower half of the torus differ by a set of area zero. -/
theorem halfBand_stripes_null :
    volume.real (quotientHalfBand ∆ quotientStripes 1) = 0 := by
  have sub : quotientHalfBand ∆ quotientStripes 1 ⊆ (univ : Set UnitAddCircle) ×ˢ {(0 : UnitAddCircle)} := by
    intro x hx
    refine ⟨trivial, ?_⟩
    have hmem : (AddCircle.measurableEquivIco 1 0 x.2 : ℝ) ∈ Ico (0:ℝ) (0+1) :=
      (AddCircle.measurableEquivIco 1 0 x.2).property
    have hy0 : (AddCircle.measurableEquivIco 1 0 x.2 : ℝ) = 0 := by
      by_contra hne
      have iff := half_iff_stripe hmem hne
      exact (Set.mem_symmDiff.mp hx).elim (fun h => h.2 (iff.mp h.1)) (fun h => h.2 (iff.mpr h.1))
    have e : ((AddCircle.equivIco 1 0 x.2 : ℝ) : UnitAddCircle) = x.2 := AddCircle.coe_equivIco
    change ((AddCircle.measurableEquivIco 1 0 x.2 : ℝ) : UnitAddCircle) = x.2 at e
    rw [hy0] at e
    exact e.symm.trans (QuotientAddGroup.mk_zero _)
  have hnull : volume ((univ : Set UnitAddCircle) ×ˢ {(0 : UnitAddCircle)}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, ← Metric.closedBall_zero,
      AddCircle.volume_closedBall]
    simp
  unfold Measure.real
  rw [measure_mono_null sub hnull, ENNReal.toReal_zero]

end Superexponential.Smoothing.TorusArea
