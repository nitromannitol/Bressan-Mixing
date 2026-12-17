import TwoThirds.EdgeShiftRegions

/-! # Conservation in the exterior of the two edge columns -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The seam is the only exception to checking column membership by the
representative when an endpoint equals one. -/
theorem Edge_column_iff_off_seam {a b : ℝ} {z : TwoTorus} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : 0 < rep z.1) : z ∈ column a b ↔ a ≤ rep z.1 ∧ rep z.1 ≤ b := by
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, hxe⟩
    have hx0 : 0 ≤ x := ha.trans hx₁
    have hx : x < 1 := by
      by_contra hn
      have e : x = 1 := le_antisymm (hx₂.trans hb) (not_lt.1 hn)
      rw [← hxe, e, rep_coe, Int.fract_one] at hz
      exact (lt_irrefl 0 hz).elim
    rw [← hxe, rep_coe_of_mem ⟨hx0, hx⟩]
    exact ⟨hx₁, hx₂⟩
  · exact fun h => ⟨rep z.1, h, coe_rep _⟩

theorem Edge_measure_inter_union_disjoint {A B U : Set TwoTorus}
    (hA : MeasurableSet A) (hAB : Disjoint A B) :
    volume (U ∩ (A ∪ B)) = volume (U ∩ A) + volume (U ∩ B) := by
  have hleft : (U ∩ (A ∪ B)) ∩ A = U ∩ A := by
    ext z
    simp only [mem_inter_iff, mem_union]
    tauto
  have hright : (U ∩ (A ∪ B)) \ A = U ∩ B := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    by_cases ha : z ∈ A
    · have hb : z ∉ B := fun hb => Set.disjoint_left.1 hAB ha hb
      simp [ha, hb]
    · simp [ha]
  rw [← hleft, ← hright]
  exact (measure_inter_add_sdiff _ hA).symm

/-- A map that translates the three exterior strips preserves the
same-color pair area outside the two columns. -/
theorem Edge_exterior_sameColor {f : TwoTorus → TwoTorus} {X : Set TwoTorus}
    {s a b c d u v w : ℝ} (hf : AeBij f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hL : ∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a → f z = down u z)
    (hM : ∀ z : TwoTorus, b < rep z.1 → rep z.1 < c → f z = down v z)
    (hR : ∀ z : TwoTorus, d < rep z.1 → f z = down w z) :
    volume (Edge_sameColor s (f '' X) ∩ (column a b ∪ column c d)ᶜ) =
      volume (Edge_sameColor s X ∩ (column a b ∪ column c d)ᶜ) := by
  let left : Set TwoTorus := {z | 0 < rep z.1 ∧ rep z.1 < a}
  let middle : Set TwoTorus := {z | b < rep z.1 ∧ rep z.1 < c}
  let right : Set TwoTorus := {z | d < rep z.1}
  let outside : Set TwoTorus := (column a b ∪ column c d)ᶜ
  have hml : MeasurableSet left := (measurable_rep.comp measurable_fst) measurableSet_Ioo
  have hmm : MeasurableSet middle := (measurable_rep.comp measurable_fst) measurableSet_Ioo
  have hmr : MeasurableSet right := (measurable_rep.comp measurable_fst) measurableSet_Ioi
  have hl := Edge_sameColor_shift_volume (E := left) (s := s) (fun _ _ => Iff.rfl)
    (Edge_image_on_shift_region (X := X) (d := u) hf hml (fun _ _ => Iff.rfl) fun _ hz => hL _ hz.1 hz.2)
  have hm := Edge_sameColor_shift_volume (E := middle) (s := s) (fun _ _ => Iff.rfl)
    (Edge_image_on_shift_region (X := X) (d := v) hf hmm (fun _ _ => Iff.rfl) fun _ hz => hM _ hz.1 hz.2)
  have hr := Edge_sameColor_shift_volume (E := right) (s := s) (fun _ _ => Iff.rfl)
    (Edge_image_on_shift_region (X := X) (d := w) hf hmr (fun _ _ => Iff.rfl) fun _ hz => hR _ hz)
  have hx : ∀ᵐ z : TwoTorus, 0 < rep z.1 := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) (volume_lines (finite_singleton (0 : UnitAddCircle))
      (G := ∅) finite_empty)
    left
    have he : rep z.1 = 0 := le_antisymm (not_lt.1 hz) (rep_mem z.1).1
    exact mem_singleton_iff.2 (by rw [← coe_rep z.1, he, AddCircle.coe_zero])
  have hzone : outside =ᵐ[volume] (left ∪ (middle ∪ right) : Set TwoTorus) := by
    filter_upwards [hx] with z hz
    apply propext
    change z ∈ outside ↔ z ∈ left ∪ (middle ∪ right)
    simp only [outside, left, middle, right, mem_compl_iff, mem_union, mem_setOf_eq,
      Edge_column_iff_off_seam ha (hbc.trans (hcd.trans hd)) hz,
      Edge_column_iff_off_seam (ha.trans (hab.trans hbc)) hd hz]
    rw [not_or]
    constructor
    · rintro ⟨hfirst, hsecond⟩
      by_cases hlo : rep z.1 < a
      · exact Or.inl ⟨hz, hlo⟩
      · have hmid : b < rep z.1 := lt_of_not_ge fun hh => hfirst ⟨not_lt.1 hlo, hh⟩
        by_cases hhi : rep z.1 < c
        · exact Or.inr (Or.inl ⟨hmid, hhi⟩)
        · exact Or.inr (Or.inr (lt_of_not_ge fun hh => hsecond ⟨not_lt.1 hhi, hh⟩))
    · rintro (hlo | hmid | hhi)
      · exact ⟨fun h => (not_lt_of_ge h.1 hlo.2), fun h => by linarith [h.1, hlo.2]⟩
      · exact ⟨fun h => (not_lt_of_ge h.2 hmid.1), fun h => (not_lt_of_ge h.1 hmid.2)⟩
      · exact ⟨fun h => by linarith [h.2], fun h => (not_lt_of_ge h.2 hhi)⟩
  have hsep₁ : Disjoint left (middle ∪ right) := by
    refine Set.disjoint_left.2 fun z hz h => ?_
    rcases h with h | h
    · linarith [hz.2, h.1]
    · change d < rep z.1 at h
      linarith [hz.2]
  have hsep₂ : Disjoint middle right := by
    refine Set.disjoint_left.2 fun z hz hw => ?_
    change d < rep z.1 at hw
    linarith [hz.2]
  have hvol (U : Set TwoTorus) :
      volume (U ∩ outside) = volume (U ∩ left) + (volume (U ∩ middle) + volume (U ∩ right)) := by
    have hae : (U ∩ outside : Set TwoTorus) =ᵐ[volume] (U ∩ (left ∪ (middle ∪ right)) : Set TwoTorus) :=
      hzone.mono fun z hz => by
        apply propext
        change (z ∈ U ∧ z ∈ outside) ↔ (z ∈ U ∧ z ∈ left ∪ (middle ∪ right))
        simp only [show z ∈ outside ↔ z ∈ left ∪ (middle ∪ right) from Iff.of_eq hz]
    rw [measure_congr hae, Edge_measure_inter_union_disjoint hml hsep₁,
      Edge_measure_inter_union_disjoint hmm hsep₂]
  change volume (Edge_sameColor s (f '' X) ∩ outside) = volume (Edge_sameColor s X ∩ outside)
  rw [hvol, hvol, hl, hm, hr]

end TwoThirds
