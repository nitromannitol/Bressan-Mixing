import TwoThirds.EdgeErr

/-! # Color pairs in Step 2

The prepared material fills the same-color pairs at the start of Step 2. The
finished material fills the same-color pairs at its end. These sets can be
tracked even when the individual prepared tiles are scattered.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The points for which the color is the same after going up by a half-period. -/
def Edge_sameColor (s : ℝ) (Y : Set TwoTorus) : Set TwoTorus :=
  {z | z ∈ Y ↔ up s z ∈ Y}

theorem Edge_sameColor_congr {s : ℝ} {X Y E : Set TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn X Y E) :
    AgreeOn (Edge_sameColor s X) (Edge_sameColor s Y) E := by
  have hshift := Edge_ae_add (pt 0 s) (Edge_ae_of_agree h)
  refine Edge_agree_of_ae ?_
  filter_upwards [Edge_ae_of_agree h, hshift] with z h₁ h₂ hz
  have ht := h₂ (show z + pt 0 s ∈ E by rw [← Edge_up_pt]; exact (hE z).2 hz)
  rw [← Edge_up_pt] at ht
  simp only [Edge_sameColor, mem_setOf_eq, h₁ hz, ht]

/-- A periodic reference pattern supplies the entire paired region. -/
theorem Edge_sameColor_periodic {s : ℝ} {X Y E : Set TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn X Y E)
    (hy : ∀ z, up s z ∈ Y ↔ z ∈ Y) :
    AgreeOn (Edge_sameColor s X) univ E := by
  refine Edge_agree_trans (Edge_sameColor_congr hE h) (Edge_agree_of_eq_on fun z _ => ?_)
  simp only [Edge_sameColor, mem_setOf_eq, hy, iff_self, mem_univ]

/-- Ordinary stripes contribute no same-color pairs to their region. -/
theorem Edge_sameColor_antiperiodic {s : ℝ} {X Y E : Set TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn X Y E)
    (hy : ∀ z, up s z ∈ Y ↔ z ∉ Y) :
    AgreeOn (Edge_sameColor s X) ∅ E := by
  refine Edge_agree_trans (Edge_sameColor_congr hE h) (Edge_agree_of_eq_on fun z _ => ?_)
  simp only [Edge_sameColor, mem_setOf_eq, hy, mem_empty_iff_false]
  tauto

/-- Reversing a completed tile exchange also transports the equal-color pairs.
Periodicity of the reversal is needed only on the tiles under consideration. -/
theorem Edge_sameColor_pullback {s : ℝ} {X Y E : Set TwoTorus} {g : TwoTorus → TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn X (g ⁻¹' Y) E)
    (hg : ∀ z ∈ E, g (up s z) = up s (g z)) :
    AgreeOn (Edge_sameColor s X) (g ⁻¹' Edge_sameColor s Y) E := by
  refine Edge_agree_trans (Edge_sameColor_congr hE h) (Edge_agree_of_eq_on fun z hz => ?_)
  simp only [Edge_sameColor, mem_setOf_eq, mem_preimage, hg z hz]

/-- A rigid translation of a region commutes with forming its equal-color pairs. -/
theorem Edge_sameColor_shift {s d : ℝ} {Y Z E : Set TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn Z {z | up d z ∈ Y} E) :
    AgreeOn (Edge_sameColor s Z) {z | up d z ∈ Edge_sameColor s Y} E :=
  Edge_sameColor_pullback hE h fun z _ => Edge_up_up d s z

/-- A bijection whose two directions preserve measure preserves the outer
measure of every preimage, including preimages of arbitrary sets. -/
theorem Edge_measure_preimage_inverse {f g : TwoTorus → TwoTorus}
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume)
    (hinv : Function.RightInverse g f) (A : Set TwoTorus) :
    volume (f ⁻¹' A) = volume A := by
  apply le_antisymm (hf.measure_preimage_le A)
  have hpre : g ⁻¹' (f ⁻¹' A) = A := by
    ext z
    simp only [mem_preimage, hinv z]
  simpa only [hpre] using hg.measure_preimage_le (f ⁻¹' A)

/-- A periodic, measure-preserving reversal transports the same-color pairs
within any region it preserves. -/
theorem Edge_sameColor_volume {s : ℝ} {X Y E : Set TwoTorus} {f g : TwoTorus → TwoTorus}
    (hE : ∀ z, up s z ∈ E ↔ z ∈ E) (h : AgreeOn X (f ⁻¹' Y) E)
    (hc : ∀ z ∈ E, f (up s z) = up s (f z)) (hregion : ∀ z, f z ∈ E ↔ z ∈ E)
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume)
    (hi : Function.RightInverse g f) :
    volume (Edge_sameColor s X ∩ E) = volume (Edge_sameColor s Y ∩ E) := by
  have he := Edge_ae_of_agree (Edge_sameColor_pullback hE h hc)
  have hsets : (Edge_sameColor s X ∩ E : Set TwoTorus) =ᵐ[volume] f ⁻¹' (Edge_sameColor s Y ∩ E) := by
    filter_upwards [he] with z hz
    apply propext
    change (z ∈ Edge_sameColor s X ∧ z ∈ E) ↔ (f z ∈ Edge_sameColor s Y ∧ f z ∈ E)
    rw [hregion z]
    exact and_congr_left hz
  rw [measure_congr hsets, Edge_measure_preimage_inverse hf hg hi]

/-- Two horizontal regions that repeat after `s` can be exchanged without
changing the phase of same-color pairs. -/
theorem Edge_exchange_up {s : ℝ} {A B : Set TwoTorus} {d : TwoTorus}
    (hA : ∀ z, up s z ∈ A ↔ z ∈ A) (hB : ∀ z, up s z ∈ B ↔ z ∈ B) (z : TwoTorus) :
    exchange A B d (up s z) = up s (exchange A B d z) := by
  by_cases ha : z ∈ A
  · rw [Edge_ex_pos ((hA z).2 ha), Edge_ex_pos ha, Edge_up_pt, Edge_up_pt]
    abel
  · have ha' : up s z ∉ A := fun h => ha ((hA z).1 h)
    by_cases hb : z ∈ B
    · rw [Edge_ex_mid ha' ((hB z).2 hb), Edge_ex_mid ha hb, Edge_up_pt, Edge_up_pt]
      abel
    · rw [Edge_ex_out ha' (fun h => hb ((hB z).1 h)), Edge_ex_out ha hb]

/-- Finishing a prepared column replaces one periodic pattern by another.
For same-color pairs it has only the effect of its exterior shift. -/
theorem Edge_fin_sameColor {s d x y : ℝ} {X Z P F : Set TwoTorus}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hp : ∀ z, up s z ∈ P ↔ z ∈ P) (hf : ∀ z, up s z ∈ F ↔ z ∈ F)
    (hP : AgreeOn X P (column x y)) (hF : AgreeOn Z F (column x y))
    (hL : AgreeOn Z X {z | 0 < rep z.1 ∧ rep z.1 < x})
    (hR : AgreeOn Z {z | up d z ∈ X} {z | y < rep z.1}) :
    AgreeOn (Edge_sameColor s Z)
      ((Move.shift y 1 (-d)).map ⁻¹' Edge_sameColor s X) univ := by
  classical
  let f := (Move.shift y 1 (-d)).map
  have hxc (z : TwoTorus) : (f z).1 = z.1 := by
    simp only [f, Move.map]
    split <;> rfl
  have hin {z : TwoTorus} (hz : y < rep z.1) : f z = up d z := by
    have hcol : z ∈ column y 1 := ⟨rep z.1, ⟨hz.le, (rep_mem z.1).2.le⟩, coe_rep _⟩
    simp only [f, Move.map, hcol, if_true, down, up, AddCircle.coe_neg, sub_neg_eq_add]
  have hout {z : TwoTorus} (hz : 0 < rep z.1 ∧ rep z.1 < x) : f z = z := by
    have hcol := Edge_not_mem_column (le_trans hx hxy) le_rfl (z := z)
      (Or.inl ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩)
    simp only [f, Move.map, hcol, if_false]
  have left : AgreeOn (Edge_sameColor s Z) (f ⁻¹' Edge_sameColor s X)
      {z | 0 < rep z.1 ∧ rep z.1 < x} :=
    Edge_agree_trans (Edge_sameColor_congr (fun _ => Iff.rfl) hL)
      (Edge_agree_of_eq_on fun z hz => by
        change z ∈ Edge_sameColor s X ↔ f z ∈ Edge_sameColor s X
        rw [hout hz])
  have right : AgreeOn (Edge_sameColor s Z) (f ⁻¹' Edge_sameColor s X) {z | y < rep z.1} :=
    Edge_agree_trans (Edge_sameColor_shift (fun _ => Iff.rfl) hR)
      (Edge_agree_of_eq_on fun z hz => by
        change up d z ∈ Edge_sameColor s X ↔ f z ∈ Edge_sameColor s X
        rw [hin hz])
  have full := Edge_sameColor_periodic (fun _ => Iff.rfl) hP hp
  have hpre : AgreeOn univ (f ⁻¹' Edge_sameColor s X) (column x y) := by
    refine Edge_agree_of_ae ?_
    have ae := (shift_aeBij y 1 (-d)).1.quasiMeasurePreserving.ae (Edge_ae_of_agree full)
    filter_upwards [ae] with z hz hcol
    have hcol' : f z ∈ column x y := by
      obtain ⟨a, ha, e⟩ := hcol
      exact ⟨a, ha, e.trans (hxc z).symm⟩
    exact (hz hcol').symm
  have center :=
    Edge_agree_trans (Edge_sameColor_periodic (fun _ => Iff.rfl) hF hf) hpre
  refine Edge_agree_lines (F := {((0 : ℝ) : UnitAddCircle)}) (finite_singleton _)
    (Edge_agree_union (Edge_agree_union left right) center) fun z _ => ?_
  rcases (rep_mem z.1).1.eq_or_lt with h0 | h0
  · exact Or.inr (mem_singleton_iff.2 (by rw [← coe_rep z.1, ← h0]))
  · refine Or.inl ?_
    by_cases hleft : rep z.1 < x
    · exact Or.inl (Or.inl ⟨h0, hleft⟩)
    · by_cases hright : y < rep z.1
      · exact Or.inl (Or.inr hright)
      · exact Or.inr ((mem_column_iff hx hy z).2 ⟨not_lt.1 hleft, not_lt.1 hright⟩)

end TwoThirds
