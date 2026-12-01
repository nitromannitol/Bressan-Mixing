import Superexponential.ShiftFieldBase

/-!
# The profile of a shift

The field `shiftField α β s` lifted to the plane is `(0, f(p₀))` with the profile
`f = shiftProfile α β s`, which is `s` on the lift of `[α, β]` to the line and `0` elsewhere. The
profile is measurable, bounded by `|s|` and one-periodic. On `[α, α + 1)` it is `s` on `[α, β]`
and `0` elsewhere.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

/-- The profile of the shift of the column `([α, β] × ℝ) mod ℤ²` by `s`: `s` on the lift of
`[α, β]` to the line, and `0` elsewhere. -/
def shiftProfile (α β s : ℝ) (x : ℝ) : ℝ :=
  open scoped Classical in
  if (x : UnitAddCircle) ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β then s else 0

theorem project_mem_column_iff (α β : ℝ) (p : Plane) : project p ∈ column α β ↔
    (p 0 : UnitAddCircle) ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β := by
  constructor
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, e⟩
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, e⟩

theorem shiftField_project (α β s : ℝ) (p : Plane) :
    shiftField α β s (project p) = shiftProfile α β s (p 0) • planePoint 0 1 := by
  classical
  have h := project_mem_column_iff α β p
  unfold shiftField shiftProfile
  by_cases hc : project p ∈ column α β
  · rw [if_pos hc, if_pos (h.mp hc)]
    ext i; fin_cases i <;> simp [planePoint]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]
    ext i; fin_cases i <;> simp [planePoint]

theorem measurable_shiftProfile (α β s : ℝ) : Measurable (shiftProfile α β s) := by
  classical
  have hc : IsClosed ((fun t : ℝ => (t : UnitAddCircle)) '' Icc α β) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hm : MeasurableSet ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹'
      ((fun t : ℝ => (t : UnitAddCircle)) '' Icc α β)) :=
    (hc.preimage (AddCircle.continuous_mk' 1)).measurableSet
  exact Measurable.ite hm measurable_const measurable_const

theorem abs_shiftProfile_le (α β s x : ℝ) : |shiftProfile α β s x| ≤ |s| := by
  unfold shiftProfile
  split_ifs <;> simp

theorem shiftProfile_add_one (α β s x : ℝ) :
    shiftProfile α β s (x + 1) = shiftProfile α β s x := by
  unfold shiftProfile
  rw [AddCircle.coe_add_period]

theorem shiftProfile_of_mem {α β s x : ℝ} (hx : x ∈ Icc α β) : shiftProfile α β s x = s := by
  unfold shiftProfile
  rw [if_pos ⟨x, hx, rfl⟩]

theorem shiftProfile_of_not_mem {α β s x : ℝ} (hβ : β ≤ α + 1) (hx : x ∈ Ico α (α + 1))
    (hxn : x ∉ Icc α β) : shiftProfile α β s x = 0 := by
  unfold shiftProfile
  rw [if_neg]
  rintro ⟨t, ht, e⟩
  rcases lt_or_eq_of_le (ht.2.trans hβ) with hlt | heq
  · have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := α) (p := 1) ⟨ht.1, hlt⟩ hx).mp e
    exact hxn (this ▸ ht)
  · have e' : ((α : ℝ) : UnitAddCircle) = x := by
      rw [← e]
      show _ = ((t : ℝ) : UnitAddCircle)
      rw [heq, AddCircle.coe_add_period]
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := α) (p := 1)
      ⟨le_rfl, by linarith⟩ hx).mp e'
    exact hxn ⟨hx.1, by linarith [ht.1, ht.2, this]⟩

end Superexponential
