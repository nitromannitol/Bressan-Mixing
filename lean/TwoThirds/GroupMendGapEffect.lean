import TwoThirds.GroupMendProgram

/-!
On the finished gap, the mended read goes back to the same gap. On an outgoing segment strip,
the mend instead reads the opposite side of that gap, within distance a of its adjacent segment.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_add_coords {z : TwoTorus} {d : ℝ} (h0 : 0 ≤ rep z.1 + d)
    (h1 : rep z.1 + d < 1) :
    rep (z + pt d 0).1 = rep z.1 + d ∧ (z + pt d 0).2 = z.2 :=
  ⟨GroupMend_rep_add h0 h1, by simp [pt]⟩

theorem GroupMend_sub_coords {z : TwoTorus} {d : ℝ} (h0 : 0 ≤ rep z.1 - d)
    (h1 : rep z.1 - d < 1) :
    rep (z - pt d 0).1 = rep z.1 - d ∧ (z - pt d 0).2 = z.2 :=
  ⟨GroupMend_rep_sub h0 h1, by simp [pt]⟩

theorem GroupMend_horizontal_rows {H : ℝ} {z w : TwoTorus} (he : w.2 = z.2) :
    w ∈ rowsR H ↔ z ∈ rowsR H := by simp [rowsR, he]

theorem GroupMend_read_inside_R {l r H a : ℝ} {flip : Bool} {X : Set TwoTorus} {z : TwoTorus}
    (hr : z ∈ rowsR H) (hl : l < rep z.1 - a) :
    z ∈ GroupMend_read l r H a flip X ↔ z - pt a 0 ∈ X := by
  simp [GroupMend_read, hr, show ¬rep z.1 ≤ l + a by linarith]

theorem GroupMend_read_inside_L {l r H a : ℝ} {flip : Bool} {X : Set TwoTorus} {z : TwoTorus}
    (hr : z ∉ rowsR H) (hl : rep z.1 + a < r) :
    z ∈ GroupMend_read l r H a flip X ↔ z + pt a 0 ∈ X := by
  simp [GroupMend_read, hr, hl.not_ge]

theorem GroupMend_gapMove_toRight {H a X Y : ℝ} (_hgap : a ≤ Y - X)
    {z : TwoTorus} (hz : X - a < rep z.1) (hz' : rep z.1 < X) (hr : z ∉ rowsR H) :
    GroupMend_gapMap H a X Y z = z + pt (Y - X) 0 := by
  simp [GroupMend_gapMap, hr, swapColumns, hz, hz', pt,
    show X - a + a = X by ring, show Y - a - (X - a) = Y - X by ring]
  exact Prod.ext rfl (by simp)

theorem GroupMend_gapMove_toLeft {H a X Y : ℝ} (hgap : a ≤ Y - X)
    {z : TwoTorus} (hz : Y < rep z.1) (hz' : rep z.1 < Y + a) (hr : z ∈ rowsR H) :
    GroupMend_gapMap H a X Y z = z - pt (Y - X) 0 := by
  have hn : ¬ (X < rep z.1 ∧ rep z.1 < X + a) := by intro h; linarith [h.2]
  simp [GroupMend_gapMap, hr, swapColumns, hn, hz, hz', pt]
  exact Prod.ext rfl (by simp)

theorem GroupMend_gap_source {H a X Y l r : ℝ} (ha : 0 < a) (hgap : 4 * a ≤ Y - X)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlX : l ≤ X - a) (hYr : Y + a ≤ r)
    (hmul : Sec4_Mul a (Y - X))
    {z : TwoTorus} (hz : z ∈ GroupMend_band X Y)
    (hn0 : rep z.1 ≠ X + a) (hn1 : rep z.1 ≠ Y - a) :
    let w := GroupMend_gapMap H a X Y z
    let p := if z ∈ rowsR H then w - pt a 0 else w + pt a 0
    p.2 = z.2 ∧ p ∈ GroupMend_band X Y ∧ w ∈ GroupMend_band l r ∧
      (∃ d, Sec4_Mul a d ∧ p = z + pt d 0) ∧
      ∀ {flip : Bool} {S : Set TwoTorus}, w ∈ GroupMend_read l r H a flip S ↔ p ∈ S := by
  let w := GroupMend_gapMap H a X Y z
  have hx0 := hz.1
  have hx1 := hz.2
  by_cases hR : z ∈ rowsR H
  · have he (d : ℝ) (hd : Sec4_Mul a d) (hw : w = z + pt d 0)
        (h0 : X < rep z.1 + d - a) (h1 : rep z.1 + d - a < Y) (h2 : rep z.1 + d < 1) :
        (w - pt a 0).2 = z.2 ∧ w - pt a 0 ∈ GroupMend_band X Y ∧ w ∈ GroupMend_band l r ∧
          (∃ d, Sec4_Mul a d ∧ w - pt a 0 = z + pt d 0) ∧
          ∀ {flip : Bool} {S : Set TwoTorus},
            w ∈ GroupMend_read l r H a flip S ↔ w - pt a 0 ∈ S := by
      have wcoord := GroupMend_add_coords (z := z) (d := d) (by linarith) h2
      rw [← hw] at wcoord
      have pcoord := GroupMend_sub_coords (z := w) (d := a)
        (by rw [wcoord.1]; linarith) (by rw [wcoord.1]; linarith)
      refine ⟨pcoord.2.trans wcoord.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [pcoord.1, wcoord.1]; exact h0
      · rw [pcoord.1, wcoord.1]; exact h1
      · rw [wcoord.1]; linarith
      · rw [wcoord.1]; linarith
      · refine ⟨d - a, hd.sub (Sec4_Mul.refl a), ?_⟩
        rw [hw, ← grp_pt_neg, add_assoc, ← pt_add, add_zero, sub_eq_add_neg]
      · exact GroupMend_read_inside_R ((GroupMend_horizontal_rows wcoord.2).2 hR)
          (by rw [wcoord.1]; linarith)
    change let p := if z ∈ rowsR H then w - pt a 0 else w + pt a 0; _
    simp only [if_pos hR]
    rcases lt_or_gt_of_ne hn0 with hm | hm
    · have hw : w = z + pt (Y - X) 0 := by
        dsimp [w, GroupMend_gapMap]; rw [if_pos hR]
        simp [swapColumns, hx0, hm, pt]
        exact Prod.ext rfl (by simp)
      exact he _ hmul hw (by linarith) (by linarith) (by linarith)
    · have hw : w = z + pt 0 0 := by
        dsimp [w, GroupMend_gapMap]; rw [if_pos hR]
        simp [swapColumns, hm.not_gt, hx1.not_gt, pt]
      exact he _ (Sec4_Mul.zero _) hw (by linarith) (by linarith) (by linarith)
  · have he (d : ℝ) (hd : Sec4_Mul a d) (hw : w = z + pt d 0)
        (h0 : X < rep z.1 + d + a) (h1 : rep z.1 + d + a < Y) (h2 : 0 ≤ rep z.1 + d) :
        (w + pt a 0).2 = z.2 ∧ w + pt a 0 ∈ GroupMend_band X Y ∧ w ∈ GroupMend_band l r ∧
          (∃ d, Sec4_Mul a d ∧ w + pt a 0 = z + pt d 0) ∧
          ∀ {flip : Bool} {S : Set TwoTorus},
            w ∈ GroupMend_read l r H a flip S ↔ w + pt a 0 ∈ S := by
      have wcoord := GroupMend_add_coords (z := z) (d := d) h2 (by linarith)
      rw [← hw] at wcoord
      have pcoord := GroupMend_add_coords (z := w) (d := a)
        (by rw [wcoord.1]; linarith) (by rw [wcoord.1]; linarith)
      refine ⟨pcoord.2.trans wcoord.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [pcoord.1, wcoord.1]; exact h0
      · rw [pcoord.1, wcoord.1]; exact h1
      · rw [wcoord.1]; linarith
      · rw [wcoord.1]; linarith
      · refine ⟨d + a, hd.add (Sec4_Mul.refl a), ?_⟩
        rw [hw, add_assoc, ← pt_add, add_zero]
      · exact GroupMend_read_inside_L (mt (GroupMend_horizontal_rows wcoord.2).1 hR)
          (by rw [wcoord.1]; linarith)
    change let p := if z ∈ rowsR H then w - pt a 0 else w + pt a 0; _
    simp only [if_neg hR]
    rcases lt_or_gt_of_ne hn1 with hm | hm
    · have hw : w = z + pt 0 0 := by
        dsimp [w, GroupMend_gapMap]; rw [if_neg hR]
        simp [swapColumns, show X - a + a = X by ring, hx0.not_gt, hm.not_gt, pt]
      exact he _ (Sec4_Mul.zero _) hw (by linarith) (by linarith) (by linarith)
    · have hw : w = z + pt (-(Y - X)) 0 := by
        dsimp [w, GroupMend_gapMap]; rw [if_neg hR]
        simp [swapColumns, show X - a + a = X by ring, hx0.not_gt, hm, show Y - a + a = Y by ring,
          hx1, show Y - a - (X - a) = Y - X by ring]
        exact Prod.ext (by simp [pt, sub_eq_add_neg]) (by simp [pt])
      exact he _ (by simpa using (Sec4_Mul.zero a).sub hmul) hw (by linarith) (by linarith) (by linarith)

end TwoThirds
