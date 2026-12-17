import TwoThirds.Sec4_ForwardImage
import TwoThirds.Sec4_ReservePattern

/-!
# Column exchange model

The model exchange on a vertically selected set of rows is its own inverse.
Its effect on the agreement of the actual move program follows from the
forward-map calculation.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

private theorem Sec4_swap_rep_add {z : TwoTorus} {c : ℝ}
    (h₀ : 0 ≤ rep z.1 + c) (h₁ : rep z.1 + c < 1) :
    rep (z.1 + (c : UnitAddCircle)) = rep z.1 + c := by
  rw [← coe_rep z.1, ← AddCircle.coe_add]
  simpa only [coe_rep] using rep_coe_of_mem ⟨h₀, h₁⟩

/-- The two translations between disjoint strips with the same width are inverse. -/
theorem Sec4_swapColumns_invol {E : Set TwoTorus}
    (hE : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ E ↔ w ∈ E))
    {a b d : ℝ} (hab : a + d ≤ b) (ha : 0 ≤ a) (hb : b + d ≤ 1) :
    Function.Involutive (swapColumns E a b d) := by
  classical
  intro z
  by_cases hl : z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d
  · let w : TwoTorus := (z.1 + ((b - a : ℝ) : UnitAddCircle), z.2)
    have hw : rep w.1 = rep z.1 + (b - a) := Sec4_swap_rep_add (by linarith [hl.2.1])
      (by linarith [hl.2.2])
    have hno : ¬ (w ∈ E ∧ a < rep w.1 ∧ rep w.1 < a + d) := by
      intro h
      linarith [h.2.2, hl.2.1]
    have hyes : w ∈ E ∧ b < rep w.1 ∧ rep w.1 < b + d :=
      ⟨(hE w z rfl).mpr hl.1, by linarith [hl.2.1], by linarith [hl.2.2]⟩
    unfold swapColumns
    rw [if_pos hl]
    change (if w ∈ E ∧ a < rep w.1 ∧ rep w.1 < a + d then
      (w.1 + ((b - a : ℝ) : UnitAddCircle), w.2) else
      if w ∈ E ∧ b < rep w.1 ∧ rep w.1 < b + d then
      (w.1 - ((b - a : ℝ) : UnitAddCircle), w.2) else w) = z
    rw [if_neg hno, if_pos hyes]
    simp [w]
  by_cases hr : z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + d
  · let w : TwoTorus := (z.1 - ((b - a : ℝ) : UnitAddCircle), z.2)
    have hw : rep w.1 = rep z.1 - (b - a) := by
      have h := Sec4_swap_rep_add (z := z) (c := -(b - a)) (by linarith [hr.2.1])
        (by linarith [hr.2.2])
      simpa [w, AddCircle.coe_neg, sub_eq_add_neg] using h
    have hyes : w ∈ E ∧ a < rep w.1 ∧ rep w.1 < a + d :=
      ⟨(hE w z rfl).mpr hr.1, by linarith [hr.2.1], by linarith [hr.2.2]⟩
    unfold swapColumns
    rw [if_neg hl, if_pos hr]
    change (if w ∈ E ∧ a < rep w.1 ∧ rep w.1 < a + d then
      (w.1 + ((b - a : ℝ) : UnitAddCircle), w.2) else
      if w ∈ E ∧ b < rep w.1 ∧ rep w.1 < b + d then
      (w.1 - ((b - a : ℝ) : UnitAddCircle), w.2) else w) = z
    rw [if_pos hyes]
    simp [w]
  · simp only [swapColumns, if_neg hl, if_neg hr]

theorem Sec4_swapColumns_snd (E : Set TwoTorus) (a b d : ℝ) (z : TwoTorus) :
    (swapColumns E a b d z).2 = z.2 := by
  unfold swapColumns
  split_ifs <;> rfl

/-- Agreement for an actual realization of the model swap on selected rows. -/
theorem Sec4_swapColumns_image {E : Set TwoTorus}
    (hE : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ E ↔ w ∈ E))
    {a b d : ℝ} (hab : a + d ≤ b) (ha : 0 ≤ a) (hb : b + d ≤ 1)
    {ms : List Move} (hv : ∀ μ ∈ ms, μ.Valid)
    (h : ∀ᵐ z, compose ms z = swapColumns E a b d z) (X : Set TwoTorus) :
    AgreeOn (compose ms '' X) {z | swapColumns E a b d z ∈ X} univ := by
  apply Sec4_agree_forward hv
  filter_upwards [h] with z hz _
  rw [hz, Sec4_swapColumns_invol hE hab ha hb z]

/-- Columns of patterns determined by height exchange their colors. -/
theorem Sec4_swapColumn_color {a b d : ℝ} (hd : 0 ≤ d) (hab : a + d ≤ b)
    (ha : 0 ≤ a) (hb : b + d ≤ 1) {X Y P Q : Set TwoTorus}
    (hP : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ P ↔ w ∈ P))
    (hQ : ∀ z w : TwoTorus, z.2 = w.2 → (z ∈ Q ↔ w ∈ Q))
    (h : AgreeOn Y {z | swapColumns univ a b d z ∈ X} univ)
    (hl : AgreeOn X P (column a (a + d))) (hr : AgreeOn X Q (column b (b + d))) :
    AgreeOn Y Q (column a (a + d)) ∧ AgreeOn Y P (column b (b + d)) ∧
      AgreeOn Y X (column a (a + d) ∪ column b (b + d))ᶜ := by
  have hb₀ : 0 ≤ b := by linarith
  have ha₁ : a + d ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · apply Sec4_agree_closed_column ha ha₁
    apply Edge_agree_of_ae
    filter_upwards [Edge_ae_of_agree h, Edge_ae_add (pt (b - a) 0) (Edge_ae_of_agree hr)]
      with z hz hrz hzl
    let w := z + pt (b - a) 0
    have hzr : rep w.1 = rep z.1 + (b - a) := by
      simpa [w, pt] using
        (Sec4_swap_rep_add (z := z) (c := b - a) (by linarith [hzl.1]) (by linarith [hzl.2]))
    have hw : w ∈ column b (b + d) :=
      ⟨rep w.1, ⟨by linarith [hzl.1], by linarith [hzl.2]⟩, coe_rep _⟩
    have hm : swapColumns univ a b d z = w := by
      unfold swapColumns
      rw [if_pos ⟨mem_univ _, hzl⟩]
      exact Prod.ext rfl (by simp [w, pt])
    have he := hz (mem_univ _)
    change z ∈ Y ↔ swapColumns univ a b d z ∈ X at he
    rw [hm] at he
    exact he.trans ((hrz hw).trans (hQ w z (by simp [w, pt])))
  · apply Sec4_agree_closed_column hb₀ hb
    apply Edge_agree_of_ae
    filter_upwards [Edge_ae_of_agree h, Edge_ae_add (pt (a - b) 0) (Edge_ae_of_agree hl)]
      with z hz hlz hzr
    let w := z + pt (a - b) 0
    have hzl : rep w.1 = rep z.1 + (a - b) := by
      simpa [w, pt] using
        (Sec4_swap_rep_add (z := z) (c := a - b) (by linarith [hzr.1]) (by linarith [hzr.2]))
    have hw : w ∈ column a (a + d) :=
      ⟨rep w.1, ⟨by linarith [hzr.1], by linarith [hzr.2]⟩, coe_rep _⟩
    have hn : ¬ (z ∈ (univ : Set TwoTorus) ∧ a < rep z.1 ∧ rep z.1 < a + d) :=
      fun hn => by linarith [hn.2.2, hzr.1]
    have hm : swapColumns univ a b d z = w := by
      unfold swapColumns
      rw [if_neg hn, if_pos ⟨mem_univ _, hzr⟩]
      have he : a - b = -(b - a) := by ring
      apply Prod.ext
      · simp [w, pt, he, sub_eq_add_neg]
      · simp [w, pt]
    have he := hz (mem_univ _)
    change z ∈ Y ↔ swapColumns univ a b d z ∈ X at he
    rw [hm] at he
    exact he.trans ((hlz hw).trans (hP w z (by simp [w, pt])))
  · apply Edge_agree_of_ae
    filter_upwards [Edge_ae_of_agree h] with z hz he
    have hl' : ¬ (z ∈ (univ : Set TwoTorus) ∧ a < rep z.1 ∧ rep z.1 < a + d) := by
      intro hz
      exact he (Or.inl ⟨rep z.1, ⟨hz.2.1.le, hz.2.2.le⟩, coe_rep _⟩)
    have hr' : ¬ (z ∈ (univ : Set TwoTorus) ∧ b < rep z.1 ∧ rep z.1 < b + d) := by
      intro hz
      exact he (Or.inr ⟨rep z.1, ⟨hz.2.1.le, hz.2.2.le⟩, coe_rep _⟩)
    simpa only [swapColumns, if_neg hl', if_neg hr', mem_setOf_eq] using hz (mem_univ _)

end TwoThirds
