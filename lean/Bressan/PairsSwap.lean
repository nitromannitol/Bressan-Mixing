import Bressan.ScheduleMaps
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Invariance of Lebesgue measure under the actual two-strip exchange. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule

theorem stripSwap_preserving (s : Strips) : MeasurePreserving s.swap volume volume := by
  have hm : Measurable s.swap :=
    Measurable.ite measurableSet_Ico (measurable_id.add_const _)
      (Measurable.ite measurableSet_Ico (measurable_id.sub_const _) measurable_id)
  let d := s.far - s.left
  have bound (A : Set ℝ) : volume (s.swap ⁻¹' A) ≤ volume A := by
    let M := (A \ s.H) \ s.L
    let H := (fun x : ℝ => x+d) ⁻¹' (A ∩ s.H)
    let L := (fun x : ℝ => x + (-d)) ⁻¹' (A ∩ s.L)
    have inc : s.swap ⁻¹' A ⊆ H ∪ (L ∪ M) := by
      intro x hx
      change s.swap x ∈ A at hx
      by_cases hl : x ∈ s.L
      · have h := s.left_swap hl
        left
        change x+(s.far-s.left) ∈ A ∧ x+(s.far-s.left) ∈ s.H
        rw [← h.1]
        exact ⟨hx,h.2⟩
      by_cases hh : x ∈ s.H
      · have h := s.far_swap hh
        right; left
        change x + -d ∈ A ∧ x + -d ∈ s.L
        rw [← sub_eq_add_neg, ← h.1]
        exact ⟨hx,h.2⟩
      · have eq : s.swap x = x := by simp [Strips.swap,hl,hh]
        exact Or.inr (Or.inr ⟨⟨eq ▸ hx,hh⟩,hl⟩)
    have middle : (A \ s.H) ∩ s.L = A ∩ s.L := by
      ext x
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,s.exclusive h.2⟩,h.2⟩
    calc
      _ ≤ _ := measure_mono inc
      _ ≤ volume H + volume (L ∪ M) := measure_union_le _ _
      _ ≤ volume H + (volume L + volume M) := by gcongr; exact measure_union_le _ _
      _ = volume (A ∩ s.H) + (volume (A ∩ s.L) + volume M) := by
        rw [show volume H = _ from measure_preimage_add_right volume d (A ∩ s.H),
          show volume L = _ from measure_preimage_add_right volume (-d) (A ∩ s.L)]
      _ = _ := by
        rw [← middle, show volume ((A \ s.H) ∩ s.L) + volume M = volume (A \ s.H) from
          measure_inter_add_sdiff _ measurableSet_Ico]
        exact measure_inter_add_sdiff _ measurableSet_Ico
  refine ⟨hm,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hm hA]
  refine le_antisymm (bound A) ?_
  have eq : s.swap ⁻¹' (s.swap ⁻¹' A) = A := by
    ext x
    change s.swap (s.swap x) ∈ A ↔ x ∈ A
    rw [s.swap_involution]
  simpa only [eq] using bound (s.swap ⁻¹' A)

theorem stripExchange_preserving {Y : Type*} [AddCommGroup Y] [MeasureSpace Y]
    [SFinite (volume : Measure Y)] (s : Strips) :
    MeasurePreserving (s.exchange (Y := Y)) volume volume :=
  (stripSwap_preserving s).prod (MeasurePreserving.id (volume : Measure Y))

end Bressan.Pairs
