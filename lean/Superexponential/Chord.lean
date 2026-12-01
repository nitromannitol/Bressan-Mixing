import Superexponential.ChordCells
import Superexponential.Steps
import Superexponential.Smoothing.TorusArea

/-!
# The chord estimate

This file proves `ChordEstimate`, the last step of the proof of Theorem 1.2. The time-one map of the
flow descends to a measure-preserving bijection `Φ` of the torus, which agrees off a set `G` of area
at most `η` with an injective map `F` carrying `A_1` to `A_{1/N}` up to a null set. Then the lift of
`Φ(A)` differs from the lift of the stripes `A_{1/N}` by an area at most `η` in the torus, hence at
most `4 η` in a disk of radius at most one, and the disk meets the stripes `A_{1/N}` in an area
within `r / (2N)` of half of its area (`Smoothing.Chord.ideal_disk_discrepancy`).
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

open Smoothing.Chord Smoothing.Repair

/-- The stripes of the statement are the stripes of the earlier formalization on the torus. -/
theorem stripes_eq_quotientStripes {h : ℝ} (hh : 0 < h) : stripes h = quotientStripes h := by
  ext z
  change Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) < 1 / 2 ↔
    Even ⌊(AddCircle.measurableEquivIco 1 0 z.2 : ℝ) / (h / 2)⌋
  rw [Smoothing.TorusArea.fract_lt_half_iff,
    show (AddCircle.measurableEquivIco 1 0 z.2 : ℝ) / (h / 2) =
      2 * ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) by
        change (AddCircle.equivIco 1 0 z.2 : ℝ) / (h / 2) = _
        field_simp]

/-- A measure-preserving measurable equivalence preserves the area of every image. -/
theorem volume_image_of_measurePreserving (Φ : TwoTorus ≃ᵐ TwoTorus)
    (hΦ : MeasurePreserving Φ volume volume) (A : Set TwoTorus) : volume (Φ '' A) = volume A := by
  rw [Φ.image_eq_preimage_symm]
  exact hΦ.symm.measure_preimage_equiv A

/-- The image of the lower half of the torus under `Φ` differs from the stripes `A_{1/N}` by an
area at most `η`. -/
theorem volume_real_image_symmDiff_le (Φ : TwoTorus ≃ᵐ TwoTorus) (F : TwoTorus → TwoTorus)
    (G : Set TwoTorus) (N : ℕ) (η : ℝ) (hΦ : MeasurePreserving Φ volume volume)
    (hG : volume.real G ≤ η) (hF : ∀ z ∉ G, Φ z = F z) (hinj : Function.Injective F)
    (hnull : volume ((F '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0) (hN : 0 < N) :
    volume.real ((Φ '' quotientHalfBand) ∆ quotientStripes (1 / (N : ℝ))) ≤ η := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : stripes 1 = quotientStripes 1 := stripes_eq_quotientStripes one_pos
  have hT : stripes (1 / (N : ℝ)) = quotientStripes (1 / (N : ℝ)) :=
    stripes_eq_quotientStripes (by positivity)
  have hnull' : volume (quotientHalfBand ∆ quotientStripes 1) = 0 := by
    have h0 := Smoothing.TorusArea.halfBand_stripes_null
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0
  set S' := quotientHalfBand
  set S1 := quotientStripes 1
  set T := quotientStripes (1 / (N : ℝ))
  rw [h1, hT] at hnull
  have step1 : (Φ '' S') ∆ (F '' S1) ⊆ Φ '' (S' ∆ S1) ∪ Φ '' G := by
    intro z hz
    rcases hz with ⟨⟨s, hs, rfl⟩, hz⟩ | ⟨hz, hzE⟩
    · by_cases hsG : s ∈ G
      · exact Or.inr ⟨s, hsG, rfl⟩
      · have hsS1 : s ∉ S1 := fun h => hz ⟨s, h, (hF s hsG).symm⟩
        exact Or.inl ⟨s, Or.inl ⟨hs, hsS1⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hz
      obtain ⟨w, hΦw⟩ : ∃ w, Φ w = F s := ⟨Φ.symm (F s), Φ.apply_symm_apply _⟩
      by_cases hwG : w ∈ G
      · exact Or.inr ⟨w, hwG, hΦw⟩
      · have hws : w = s := hinj ((hF w hwG).symm.trans hΦw)
        subst hws
        have hwS' : w ∉ S' := fun h => hzE ⟨w, h, hΦw⟩
        exact Or.inl ⟨w, Or.inr ⟨hs, hwS'⟩, hΦw⟩
  have step2 : (Φ '' S') ∆ T ⊆ (Φ '' (S' ∆ S1) ∪ Φ '' G) ∪ ((F '' S1) ∆ T) :=
    symmDiff_triangle (Φ '' S') (F '' S1) T |>.trans (sup_le_sup_right step1 _)
  have step3 : volume ((Φ '' S') ∆ T) ≤ volume G := by
    refine (measure_mono step2).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [hnull, add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [volume_image_of_measurePreserving Φ hΦ, volume_image_of_measurePreserving Φ hΦ, hnull',
      zero_add]
  have hGfin : volume G ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono (subset_univ G))
  calc volume.real ((Φ '' S') ∆ T) ≤ volume.real G := ENNReal.toReal_mono hGfin step3
    _ ≤ η := hG

/-- Two measurable sets of the torus that differ by an area `δ` have lifts whose areas in a disk of
radius at most one differ by at most `4 δ`. -/
theorem abs_volume_real_ball_lift_sub_le {E T : Set TwoTorus} (hE : MeasurableSet E)
    (hT : MeasurableSet T) (p : Plane) {r : ℝ} (hr : r ≤ 1) :
    |volume.real (Metric.ball p r ∩ project ⁻¹' E) - volume.real (Metric.ball p r ∩ project ⁻¹' T)| ≤
      4 * volume.real (E ∆ T) := by
  have hball : volume (Metric.ball p r) ≠ ⊤ := measure_ball_lt_top.ne
  have key : ∀ A C : Set TwoTorus, MeasurableSet A → MeasurableSet C →
      volume.real (Metric.ball p r ∩ project ⁻¹' A) ≤
        volume.real (Metric.ball p r ∩ project ⁻¹' C) + 4 * volume.real (A ∆ C) := by
    intro A C hA hC
    have sub : Metric.ball p r ∩ project ⁻¹' A ⊆
        (Metric.ball p r ∩ project ⁻¹' C) ∪ (Metric.ball p r ∩ project ⁻¹' (A ∆ C)) := by
      rintro x ⟨hx, hxA⟩
      by_cases hxC : project x ∈ C
      · exact Or.inl ⟨hx, hxC⟩
      · exact Or.inr ⟨hx, Or.inl ⟨hxA, hxC⟩⟩
    have h4 : volume.real (Metric.ball p r ∩ project ⁻¹' (A ∆ C)) ≤ 4 * volume.real (A ∆ C) := by
      have := volume_ball_inter_lift_le (hA.symmDiff hC) p hr
      have hfin : (4 : ENNReal) * volume (A ∆ C) ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
      have := ENNReal.toReal_mono hfin this
      rwa [ENNReal.toReal_mul] at this
    have hfin1 : volume (Metric.ball p r ∩ project ⁻¹' C) ≠ ⊤ :=
      ne_top_of_le_ne_top hball (measure_mono inter_subset_left)
    have hfin2 : volume (Metric.ball p r ∩ project ⁻¹' (A ∆ C)) ≠ ⊤ :=
      ne_top_of_le_ne_top hball (measure_mono inter_subset_left)
    have hfin3 : volume (Metric.ball p r ∩ project ⁻¹' C ∪ Metric.ball p r ∩ project ⁻¹' (A ∆ C)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
    calc volume.real (Metric.ball p r ∩ project ⁻¹' A)
        ≤ volume.real ((Metric.ball p r ∩ project ⁻¹' C) ∪
            (Metric.ball p r ∩ project ⁻¹' (A ∆ C))) := measureReal_mono sub hfin3
      _ ≤ volume.real (Metric.ball p r ∩ project ⁻¹' C) +
          volume.real (Metric.ball p r ∩ project ⁻¹' (A ∆ C)) := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have k1 := key E T hE hT
  have k2 := key T E hT hE
  rw [symmDiff_comm T E] at k2
  rw [abs_le]
  constructor <;> linarith

/-- **The chord estimate.** -/
theorem chordEstimate : ChordEstimate := by
  intro X Φ F G N r η hΦ hcomm hG hF hinj hnull hN hr hr1 p
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hpos : 0 < Real.pi * r ^ 2 := by positivity
  set E := Φ '' quotientHalfBand with hEdef
  set T := quotientStripes (1 / (N : ℝ)) with hTdef
  have hEm : MeasurableSet E := Φ.measurableSet_image.mpr quotientHalfBand_measurable
  have hTm : MeasurableSet T := measurable_quotientStripes _
  have herr := volume_real_image_symmDiff_le Φ F G N η hΦ hG hF hinj hnull hN
  have hη : 0 ≤ η := le_trans measureReal_nonneg hG
  have hcolor : finalColor X =ᵐ[volume] project ⁻¹' E := finalColor_eq_project_ae X Φ hcomm
  have hball : volume.real (Metric.ball p r ∩ finalColor X) =
      volume.real (Metric.ball p r ∩ project ⁻¹' E) :=
    measureReal_congr ((ae_eq_refl _).inter hcolor)
  have hdiff := abs_volume_real_ball_lift_sub_le hEm hTm p hr1
  have hstripe : project ⁻¹' T = Smoothing.stripeSet (1 / (N : ℝ)) := project_quotientStripes hN
  have hideal := ideal_disk_discrepancy hh hr p
  rw [plane_ball_area p hr.le, ← hstripe] at hideal
  have hmain : |volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2| ≤
      1 / (N : ℝ) * r / 2 + 4 * η := by
    have : |volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2| ≤
        |volume.real (Metric.ball p r ∩ project ⁻¹' E) - volume.real (Metric.ball p r ∩ project ⁻¹' T)| +
        |volume.real (Metric.ball p r ∩ project ⁻¹' T) - Real.pi * r ^ 2 / 2| := by
      exact abs_sub_le _ _ _
    linarith
  unfold deviation
  rw [hball]
  have e1 : volume.real (Metric.ball p r ∩ project ⁻¹' E) / (Real.pi * r ^ 2) - 1 / 2 =
      (volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2) / (Real.pi * r ^ 2) := by
    field_simp
  rw [e1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e2 : (1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) =
      1 / (N : ℝ) * r / 2 + 8 * η := by
    field_simp
  rw [e2]
  linarith

end Superexponential
