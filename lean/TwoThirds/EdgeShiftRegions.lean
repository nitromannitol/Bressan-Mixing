import TwoThirds.EdgeTraceColors

/-! # Exterior translations and local area of same-color pairs -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

/-- The image on a vertically invariant region is determined by the
pointwise translation there. A null set can enter from outside the region. -/
theorem Edge_image_on_shift_region {f : TwoTorus → TwoTorus} {E X : Set TwoTorus} {d : ℝ}
    (hf : AeBij f) (hE : MeasurableSet E) (hinv : ∀ a z, up a z ∈ E ↔ z ∈ E)
    (h : ∀ z ∈ E, f z = down d z) :
    AgreeOn (f '' X) {z | up d z ∈ X} E := by
  have hsub : E ⊆ f ⁻¹' E := fun z hz => by
    change f z ∈ E
    rw [h z hz]
    have hneg : down d z = up (-d) z := by simp [down, up, sub_eq_add_neg]
    rw [hneg]
    exact (hinv (-d) z).2 hz
  refine measure_mono_null ?_ (hf.2 _ (null_preimage_diff hf.1 hE hsub))
  rintro z ⟨hz, hzE⟩
  rw [mem_symmDiff] at hz
  rcases hz with ⟨⟨y, hy, rfl⟩, hnot⟩ | ⟨hz, hnot⟩
  · refine ⟨y, ⟨hzE, fun hyE => hnot ?_⟩, rfl⟩
    change up d (f y) ∈ X
    rwa [h y hyE, up_down]
  · have hu : up d z ∈ E := (hinv d z).2 hzE
    exact (hnot ⟨up d z, hz, by rw [h _ hu, down_up]⟩).elim

theorem Edge_sameColor_shift_volume {s d : ℝ} {Y Z E : Set TwoTorus}
    (hE : ∀ a z, up a z ∈ E ↔ z ∈ E)
    (h : AgreeOn Z {z | up d z ∈ Y} E) :
    volume (Edge_sameColor s Z ∩ E) = volume (Edge_sameColor s Y ∩ E) := by
  have hm (d : ℝ) : MeasurePreserving (up d) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (d : UnitAddCircle))
  exact Edge_measure_of_agree_pullback (Edge_sameColor_shift (hE s) h) (hE d)
    (hm d) (hm (-d)) (fun z => by rw [Edge_up_add]; simp [up])

/-- When the same-color pair measure is conserved globally and off a
measurable region, it is conserved inside that region as well. -/
theorem Edge_sameColor_measure_inside {s : ℝ} {Y Z E : Set TwoTorus} (hE : MeasurableSet E)
    (hglobal : volume (Edge_sameColor s Z) = volume (Edge_sameColor s Y))
    (hout : volume (Edge_sameColor s Z ∩ Eᶜ) = volume (Edge_sameColor s Y ∩ Eᶜ)) :
    volume (Edge_sameColor s Z ∩ E) = volume (Edge_sameColor s Y ∩ E) := by
  have hZ := measure_inter_add_sdiff (μ := volume) (Edge_sameColor s Z) hE
  have hY := measure_inter_add_sdiff (μ := volume) (Edge_sameColor s Y) hE
  have hb := hZ.trans (hglobal.trans hY.symm)
  simp only [sdiff_eq, hout] at hb
  apply (ENNReal.add_right_inj (a := volume (Edge_sameColor s Y ∩ Eᶜ)) (measure_ne_top _ _)).1
  simpa only [add_comm] using hb

end TwoThirds
