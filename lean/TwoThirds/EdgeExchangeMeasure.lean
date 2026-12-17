import TwoThirds.EdgePairColors

/-! # Area and color pairs for repeated tile exchanges -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-- Exchanging two disjoint measurable translates by translation preserves
area. The two translated pieces contribute each other's measure. -/
theorem Edge_exchange_measurePreserving {A B : Set TwoTorus} {d : TwoTorus}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdis : Disjoint A B)
    (hAB : ∀ z ∈ A, z + d ∈ B) (hBA : ∀ z ∈ B, z - d ∈ A) :
    MeasurePreserving (exchange A B d) volume volume := by
  classical
  let f := exchange A B d
  have hp : MeasurePreserving (fun z : TwoTorus => z + d) volume volume :=
    (measurePreserving_add_right volume d.1).prod (measurePreserving_add_right volume d.2)
  have hm : MeasurePreserving (fun z : TwoTorus => z - d) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-d.1)).prod (measurePreserving_add_right volume (-d.2))
  have hf : Measurable f := by
    unfold f exchange
    exact Measurable.ite hA hp.measurable (Measurable.ite hB hm.measurable measurable_id)
  refine ⟨hf, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hf hE]
  let V := f ⁻¹' E
  change volume V = volume E
  have hVA : V ∩ A = (fun z => z + d) ⁻¹' (E ∩ B) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, V]
    constructor
    · rintro ⟨hz, ha⟩
      change f z ∈ E at hz
      rw [show f z = z + d from Edge_ex_pos ha] at hz
      exact ⟨hz, hAB z ha⟩
    · rintro ⟨hz, hb⟩
      have ha := hBA (z + d) hb
      rw [add_sub_cancel_right] at ha
      exact ⟨by simpa only [f, Edge_ex_pos ha] using hz, ha⟩
  have hVB : V ∩ B = (fun z => z - d) ⁻¹' (E ∩ A) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, V]
    constructor
    · rintro ⟨hz, hb⟩
      have ha : z ∉ A := fun h => Set.disjoint_left.1 hdis h hb
      change f z ∈ E at hz
      rw [show f z = z - d from Edge_ex_mid ha hb] at hz
      exact ⟨hz, hBA z hb⟩
    · rintro ⟨hz, ha⟩
      have hb := hAB (z - d) ha
      rw [sub_add_cancel] at hb
      have hna : z ∉ A := fun h => Set.disjoint_left.1 hdis h hb
      exact ⟨by simpa only [f, Edge_ex_mid hna hb] using hz, hb⟩
  have hVc : V \ (A ∪ B) = E \ (A ∪ B) := by
    ext z
    simp only [mem_sdiff, mem_union, not_or, mem_preimage, V]
    exact and_congr_left fun hz => by rw [show f z = z from Edge_ex_out hz.1 hz.2]
  have hpartition (U : Set TwoTorus) (hU : MeasurableSet U) :
      volume U = volume (U ∩ A) + volume (U ∩ B) + volume (U \ (A ∪ B)) := by
    rw [← measure_inter_add_sdiff U (hA.union hB), inter_union_distrib_left,
      measure_union (hdis.mono inter_subset_right inter_subset_right) (hU.inter hB)]
  rw [hpartition V (hf hE), hVA, hVB, hVc, hp.measure_preimage (hE.inter hB).nullMeasurableSet,
    hm.measure_preimage (hE.inter hA).nullMeasurableSet, add_comm (volume (E ∩ B)), ← hpartition E hE]

/-- The tile exchange preserves the measure of same-color pairs in a region
containing its support, provided the two exchanged regions repeat with period `s`. -/
theorem Edge_exchange_sameColor_volume {s : ℝ} {A B E Y Z : Set TwoTorus} {d : TwoTorus}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdis : Disjoint A B)
    (hAB : ∀ z ∈ A, z + d ∈ B) (hBA : ∀ z ∈ B, z - d ∈ A)
    (hpA : ∀ z, up s z ∈ A ↔ z ∈ A) (hpB : ∀ z, up s z ∈ B ↔ z ∈ B)
    (hpE : ∀ z, up s z ∈ E ↔ z ∈ E) (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hZ : AgreeOn Z (exchange A B d ⁻¹' Y) E) :
    volume (Edge_sameColor s Z ∩ E) = volume (Edge_sameColor s Y ∩ E) := by
  have hmp := Edge_exchange_measurePreserving hA hB hdis hAB hBA
  have hInv := Edge_exchange_invol hAB hBA hdis
  refine Edge_sameColor_volume hpE hZ (fun z _ => Edge_exchange_up hpA hpB z) ?_ hmp hmp hInv
  intro z
  by_cases ha : z ∈ A
  · rw [Edge_ex_pos ha]
    exact iff_of_true (hBE (hAB z ha)) (hAE ha)
  · by_cases hb : z ∈ B
    · rw [Edge_ex_mid ha hb]
      exact iff_of_true (hAE (hBA z hb)) (hBE hb)
    · rw [Edge_ex_out ha hb]

end TwoThirds
