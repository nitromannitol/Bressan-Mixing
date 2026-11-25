import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Local color estimate for the actual ordered horizontal leaf matching.
The first point fills the left half of a physical grid square. Its mate is
the translation by half its side. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory

structure LeafSquare where
  x : ℝ
  y : ℝ
  side : ℝ
  pos : 0 < side

def LeafSquare.left (Q : LeafSquare) : Set (ℝ × ℝ) :=
  Ico Q.x (Q.x+Q.side/2) ×ˢ Ico Q.y (Q.y+Q.side)
def LeafSquare.right (Q : LeafSquare) : Set (ℝ × ℝ) :=
  Ico (Q.x+Q.side/2) (Q.x+Q.side) ×ˢ Ico Q.y (Q.y+Q.side)
def LeafSquare.region (Q : LeafSquare) : Set (ℝ × ℝ) :=
  Ico Q.x (Q.x+Q.side) ×ˢ Ico Q.y (Q.y+Q.side)
def LeafSquare.mate (Q : LeafSquare) (p : ℝ × ℝ) : ℝ × ℝ := p + (Q.side/2,0)
def LeafSquare.failing (Q : LeafSquare) (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∈ Q.left ∧ (p ∈ E ↔ Q.mate p ∈ E)}

theorem LeafSquare.mate_mem_right (Q : LeafSquare) {p : ℝ × ℝ} (h : p ∈ Q.left) :
    Q.mate p ∈ Q.right := by
  rcases h with ⟨⟨hx,hx'⟩,hy⟩
  change (_ ≤ p.1+Q.side/2 ∧ p.1+Q.side/2 < _) ∧ p.2+0 ∈ _
  exact ⟨⟨by linarith, by linarith⟩, by simpa using hy⟩

theorem LeafSquare.color_supply (Q : LeafSquare) (E : Set (ℝ × ℝ)) (he : MeasurableSet E) :
    ENNReal.ofReal (Q.side^2/2) ≤ volume (Q.failing E) + volume (E ∩ Q.region) := by
  let A := E ∩ Q.left
  let C := E ∩ Q.right
  have hcover : Q.left ⊆ Q.failing E ∪ (A ∪ Q.mate ⁻¹' C) := by
    intro p hp
    by_cases hc : p ∈ E
    · exact Or.inr (Or.inl ⟨hc,hp⟩)
    · by_cases hm : Q.mate p ∈ E
      · exact Or.inr (Or.inr ⟨hm,Q.mate_mem_right hp⟩)
      · exact Or.inl ⟨hp,iff_of_false hc hm⟩
  have sep : Disjoint A C := by
    apply disjoint_left.mpr
    intro p hA hC
    exact not_lt_of_ge hC.2.1.1 hA.2.1.2
  have hsub : A ∪ C ⊆ E ∩ Q.region := by
    intro p h
    rcases h with ⟨he',⟨l,r⟩,hy⟩ | ⟨he',⟨l,r⟩,hy⟩
    · exact ⟨he',⟨l, by linarith [Q.pos]⟩,hy⟩
    · exact ⟨he',⟨by linarith [Q.pos],r⟩,hy⟩
  have hvol : volume Q.left = ENNReal.ofReal (Q.side^2/2) := by
    change (volume.prod volume) _ = _
    rw [LeafSquare.left, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul (div_nonneg Q.pos.le (by norm_num : (0:ℝ) ≤ 2))]
    congr 1; ring
  rw [← hvol]
  calc
    _ ≤ _ := measure_mono hcover
    _ ≤ volume (Q.failing E) + volume (A ∪ Q.mate ⁻¹' C) := measure_union_le _ _
    _ ≤ volume (Q.failing E) + (volume A + volume (Q.mate ⁻¹' C)) := by
      gcongr; exact measure_union_le _ _
    _ = volume (Q.failing E) + (volume A + volume C) := by
      have keep : MeasurePreserving Q.mate volume volume :=
        (measurePreserving_add_right (volume : Measure ℝ) (Q.side/2)).prod
          (measurePreserving_add_right (volume : Measure ℝ) 0)
      have hC : MeasurableSet C := he.inter (measurableSet_Ico.prod measurableSet_Ico)
      rw [← Measure.map_apply (μ := volume) keep.measurable hC, keep.map_eq]
    _ ≤ _ := by
      rw [← measure_union sep (he.inter (measurableSet_Ico.prod measurableSet_Ico))]
      exact add_le_add_right (measure_mono hsub) _

theorem LeafSquare.minority_supply (Q : LeafSquare) (E : Set (ℝ × ℝ)) (he : MeasurableSet E) :
    ENNReal.ofReal (Q.side^2/2) ≤ volume (Q.failing E) +
      min (volume (E ∩ Q.region)) (volume (Eᶜ ∩ Q.region)) := by
  have h : Q.failing Eᶜ = Q.failing E := by
    ext p
    simp only [LeafSquare.failing, mem_setOf_eq, mem_compl_iff]; tauto
  have first := Q.color_supply E he
  have second := Q.color_supply Eᶜ he.compl
  rw [h] at second
  rcases le_total (volume (E ∩ Q.region)) (volume (Eᶜ ∩ Q.region)) with hr | hr
  · rwa [min_eq_left hr]
  · rwa [min_eq_right hr]

end Bressan.Pairs
