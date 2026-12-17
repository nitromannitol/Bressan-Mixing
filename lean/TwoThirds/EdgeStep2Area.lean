import TwoThirds.EdgeInitialArea
import TwoThirds.EdgeExteriorArea
import TwoThirds.EdgeStep3Tiles

/-! # The ordinary parts are complementary after Step 2 -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- The area of a column of width at most one is its width. -/
theorem Edge_column_volume_eq {a b : ℝ} (hab : b - a ≤ 1) :
    volume (column a b) = ENNReal.ofReal (b - a) := by
  apply le_antisymm (Edge_column_volume hab)
  let arc : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Icc a b
  have hcol : column a b = arc ×ˢ univ := by
    ext z
    simp only [column, arc, mem_setOf_eq, mem_prod, mem_univ, and_true, mem_image]
  have hArc : MeasurableSet arc :=
    (isCompact_Icc.image QuotientAddGroup.continuous_mk).isClosed.measurableSet
  have hm := AddCircle.measurePreserving_mk (T := (1 : ℝ)) a
  rw [hcol, Measure.volume_eq_prod, Measure.prod_prod, AddCircle.measure_univ, ENNReal.ofReal_one,
    mul_one, ← hm.measure_preimage hArc.nullMeasurableSet, Measure.restrict_apply' measurableSet_Ioc,
    ← Real.volume_Ioo]
  refine measure_mono fun r hr => ?_
  exact ⟨⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩, ⟨hr.1, by linarith [hr.2]⟩⟩

/-- Once a Step 2 trace is periodic and its finishes start on prepared
columns, its two finished cores exhaust the area of the same-color pairs. -/
theorem Edge_step2_area {k J t : ℕ} {a b c d κ κ' : ℝ} {Y : Set TwoTorus}
    {f : TwoTorus → TwoTorus} {ops : List EdgeAction}
    (ht : t < J) (ha : 0 ≤ a) (hκ : a ≤ κ) (hκw : κ + Par.w k t ≤ b)
    (hsep : b < c) (hκ' : c ≤ κ') (hκ'w : κ' + Par.w k t < d) (hd : d ≤ 1)
    (hf : AeBij f)
    (hL : ∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a → f z = z)
    (hM : ∀ z : TwoTorus, b < rep z.1 → rep z.1 < c → f z = down (Par.H k t / 2) z)
    (hR : ∀ z : TwoTorus, d < rep z.1 → f z = down (Par.H k t) z)
    (hfirst : AgreeOn (f '' Y) (Par.F k J) (column κ (κ + Par.w k t)))
    (hsecond : AgreeOn (f '' Y) (Par.F k J) (column κ' (κ' + Par.w k t)))
    (hTrace : Edge_trace_matches k J t ops Y (f '' Y))
    (hsafe : ∀ op ∈ ops, op.ColorSafe k t (Par.H k t / 2) univ)
    (hinit : volume (Edge_sameColor (Par.H k t / 2) Y ∩ (column a b ∪ column c d)) ≤
      ENNReal.ofReal (2 * Par.w k t)) :
    volume (Edge_sameColor (Par.H k t / 2) (f '' Y) ∩
      ((column a b ∪ column c d) \ (column κ (κ + Par.w k t) ∪ column κ' (κ' + Par.w k t)))) = 0 := by
  have hw := Edge_w_pos k t
  let E := column a b ∪ column c d
  let core := column κ (κ + Par.w k t) ∪ column κ' (κ' + Par.w k t)
  have global := Edge_trace_sameColor_volume (E := univ) (fun _ _ => Iff.rfl)
    (Edge_shift_stripes_H k t) (Edge_F_shift_H k J t ht) hTrace hsafe
  have outside := Edge_exterior_sameColor (X := Y) (s := Par.H k t / 2) hf ha (by linarith)
    hsep.le (by linarith) hd (fun z h₁ h₂ => by rw [hL z h₁ h₂, Edge_down_zero]) hM hR
  have mass := Edge_sameColor_measure_inside ((measurableSet_column a b).union (measurableSet_column c d))
    (by simpa only [inter_univ] using global) outside
  have hsub : core ⊆ E := fun z hz => hz.elim
    (fun h => Or.inl (Edge_column_mono hκ hκw h)) (fun h => Or.inr (Edge_column_mono hκ' hκ'w.le h))
  have hDis : Disjoint (column κ (κ + Par.w k t)) (column κ' (κ' + Par.w k t)) := by
    refine Set.disjoint_left.2 fun z hz₁ hz₂ => ?_
    have h₁ := (mem_column_iff (by linarith : 0 ≤ κ) (by linarith : κ + Par.w k t < 1) z).1 hz₁
    have h₂ := (mem_column_iff (by linarith : 0 ≤ κ') (by linarith : κ' + Par.w k t < 1) z).1 hz₂
    linarith [h₁.2, h₂.1]
  have hsize : volume core = ENNReal.ofReal (2 * Par.w k t) := by
    change volume (column κ (κ + Par.w k t) ∪ column κ' (κ' + Par.w k t)) = _
    rw [measure_union hDis (measurableSet_column _ _), Edge_column_volume_eq (by linarith),
      Edge_column_volume_eq (by linarith), add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_add hw.le hw.le, two_mul]
  have hfull : AgreeOn (Edge_sameColor (Par.H k t / 2) (f '' Y)) univ core :=
    Edge_agree_union
      (Edge_sameColor_periodic (fun _ => Iff.rfl) hfirst (Edge_F_shift_H k J t ht))
      (Edge_sameColor_periodic (fun _ => Iff.rfl) hsecond (Edge_F_shift_H k J t ht))
  exact Edge_sameColor_exhausted ((measurableSet_column _ _).union (measurableSet_column _ _))
    hsub hfull (by change _ ≤ volume core; rw [hsize, mass]; exact hinit)

end TwoThirds
