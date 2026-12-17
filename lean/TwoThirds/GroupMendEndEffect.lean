import TwoThirds.GroupMendColors

/-!
The endpoint exchanges reverse the old stripe color within the selected rows while retaining
the horizontal coordinate and the selected row class. Coordinates translated by the start of a
pair also handle the last-quarter/first-quarter exchange across height one.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_frac_lift {H : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1) (v : ℝ) :
    Int.fract (rep (v : UnitAddCircle) / H) = Int.fract (v / H) := by
  rw [rep_coe]
  have e : Int.fract v / H = v / H - (((N : ℤ) * ⌊v⌋ : ℤ) : ℝ) := by
    rw [Int.fract, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination (⌊v⌋ : ℝ) * hN
  rw [e, Int.fract_sub_intCast]

theorem GroupMend_endRect_colors {H x a : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right upper : Bool) (i : ℕ) {z : TwoTorus}
    (hz : z ∈ rect x (GroupMend_endHeight H right i + if upper then H / 4 else 0) a (H / 4)) :
    (z ∈ rowsR H ↔ right = false) ∧ (z ∈ GroupMend_base H ↔ upper = right) := by
  obtain ⟨u, v, _, ⟨hv0, hv1⟩, rfl⟩ := exists_of_mem_rect hz
  change ((1 / 4 ≤ Int.fract (rep (v : UnitAddCircle) / H) ∧
    Int.fract (rep (v : UnitAddCircle) / H) < 3 / 4) ↔ right = false) ∧
    (pt u v ∈ GroupMend_base H ↔ upper = right)
  rw [GroupMend_base_frac]
  change _ ∧ (Int.fract (rep (v : UnitAddCircle) / H) < 1 / 2 ↔ upper = right)
  rw [GroupMend_frac_lift hH hN]
  let y := v / H
  change ((1 / 4 ≤ Int.fract y ∧ Int.fract y < 3 / 4) ↔ right = false) ∧
    (Int.fract y < 1 / 2 ↔ upper = right)
  have hp : ∀ m : ℤ, 0 ≤ y - m → y - m < 1 → Int.fract y = y - m := by
    intro m hm0 hm1
    exact Int.fract_eq_iff.2 ⟨hm0, hm1, m, by ring⟩
  cases right <;> cases upper <;> simp only [GroupMend_endHeight, Bool.false_eq_true,
    Bool.true_eq, eq_self, if_true, if_false, add_zero, iff_false, iff_true] at hv0 hv1 ⊢
  · have h0 : (i : ℝ) + 1 / 4 < y := by dsimp [y]; rw [lt_div_iff₀ hH]; nlinarith
    have h1 : y < (i : ℝ) + 1 / 2 := by dsimp [y]; rw [div_lt_iff₀ hH]; nlinarith
    have hf := hp (i : ℤ) (by push_cast; linarith) (by push_cast; linarith)
    rw [hf]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have h0 : (i : ℝ) + 1 / 2 < y := by dsimp [y]; rw [lt_div_iff₀ hH]; nlinarith
    have h1 : y < (i : ℝ) + 3 / 4 := by dsimp [y]; rw [div_lt_iff₀ hH]; nlinarith
    have hf := hp (i : ℤ) (by push_cast; linarith) (by push_cast; linarith)
    rw [hf]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have h0 : (i : ℝ) - 1 / 4 < y := by dsimp [y]; rw [lt_div_iff₀ hH]; nlinarith
    have h1 : y < i := by dsimp [y]; rw [div_lt_iff₀ hH]; nlinarith
    have hf := hp ((i : ℤ) - 1) (by push_cast; linarith) (by push_cast; linarith)
    rw [hf]; push_cast
    exact ⟨fun h => by linarith [h.2], by linarith⟩
  · have h0 : (i : ℝ) < y := by dsimp [y]; rw [lt_div_iff₀ hH]; nlinarith
    have h1 : y < (i : ℝ) + 1 / 4 := by dsimp [y]; rw [div_lt_iff₀ hH]; nlinarith
    have hf := hp (i : ℤ) (by push_cast; linarith) (by push_cast; linarith)
    rw [hf]; push_cast
    exact ⟨fun h => by linarith [h.1], by linarith⟩

theorem GroupMend_endMap_fix_other_rows {H a x : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right : Bool) {z : TwoTorus} (hz : ¬ (z ∈ rowsR H ↔ right = false)) :
    GroupMend_endMap H a x right N z = z := by
  apply ex_none
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hz (GroupMend_endRect_colors hH hN right false i.val (by simpa using hi)).1
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hz (GroupMend_endRect_colors hH hN right true i.val (by simpa using hi)).1

theorem GroupMend_end_cover {H a x : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right : Bool) {z : TwoTorus} (hz : z ∈ GroupMend_band x (x + a))
    (hrow : z ∈ rowsR H ↔ right = false)
    (hgrid : ∀ j : ℤ, z.2 ≠ ((((j : ℝ) * (H / 4) : ℝ)) : UnitAddCircle)) :
    z ∈ GroupMend_endLower H a x right N ∪ GroupMend_endUpper H a x right N := by
  let q := H / 4
  let offset := if right then -q else q
  let u := rep (z.2 - (offset : UnitAddCircle))
  let j := ⌊u / H⌋₊
  let f := Int.fract (u / H)
  have hu0 : 0 ≤ u := (rep_mem _).1
  have hu1 : u < 1 := (rep_mem _).2
  have huv : 0 ≤ u / H := div_nonneg hu0 hH.le
  have hj : j < N := (Nat.floor_lt huv).2 (by rw [div_lt_iff₀ hH, hN]; exact hu1)
  have hef : u / H = (j : ℝ) + f := by
    dsimp [j, f]; rw [Int.fract, natCast_floor_eq_intCast_floor huv]; ring
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hu : u = H * ((j : ℝ) + f) := by
    have := (div_eq_iff hH.ne').1 hef
    linarith
  have ez : pt (rep z.1) (offset + u) = z := by
    refine Prod.ext (coe_rep _) ?_
    change (((offset + u : ℝ)) : UnitAddCircle) = z.2
    rw [AddCircle.coe_add, coe_rep]
    abel
  have ephase : Int.fract (rep z.2 / H) = Int.fract (offset / H + f) := by
    conv_lhs => rw [← ez]
    change Int.fract (rep ((offset + u : ℝ) : UnitAddCircle) / H) = _
    rw [GroupMend_frac_lift hH hN, add_div, hef, ← add_assoc,
      add_comm (offset / H) (j : ℝ), add_assoc, ← Int.cast_natCast]
    exact Int.fract_intCast_add _ _
  have hnot (b : ℤ) (hb : f = (b : ℝ) / 4) : False := by
    let e : ℤ := if right then -1 else 1
    apply hgrid (4 * (j : ℤ) + b + e)
    have hx : offset = (e : ℝ) * q := by cases right <;> simp [offset, e]
    rw [← ez]
    change ((offset + u : ℝ) : UnitAddCircle) = _
    congr 1
    rw [hu, hb, hx]
    push_cast
    dsimp [q]
    ring
  have hlow : f < 1 / 2 := by
    by_contra! hf
    have hphase := ephase
    cases right
    · have hOff : offset / H = 1 / 4 := by dsimp [offset, q]; field_simp
      rw [hOff] at hphase
      have hzR : z ∈ rowsR H := hrow.2 rfl
      change 1 / 4 ≤ Int.fract (rep z.2 / H) ∧ Int.fract (rep z.2 / H) < 3 / 4 at hzR
      rw [hphase] at hzR
      by_cases hff : f < 3 / 4
      · have e : Int.fract (1 / 4 + f) = 1 / 4 + f := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
        rw [e] at hzR
        linarith [hzR.2]
      · have e : Int.fract (1 / 4 + f) = 1 / 4 + f - 1 :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, 1, by norm_num⟩
        rw [e] at hzR
        linarith [hzR.1]
    · have hOff : offset / H = -1 / 4 := by dsimp [offset, q]; field_simp
      rw [hOff] at hphase
      have hzR : z ∉ rowsR H := fun hzR => by simpa using hrow.1 hzR
      apply hzR
      change 1 / 4 ≤ Int.fract (rep z.2 / H) ∧ Int.fract (rep z.2 / H) < 3 / 4
      rw [hphase, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      exact ⟨by linarith, by linarith⟩
  have hf0' : 0 < f := lt_of_le_of_ne hf0 (fun e => hnot 0 (by simpa using e.symm))
  have hfq : f ≠ 1 / 4 := fun e => hnot 1 (by simpa using e)
  have hOff : GroupMend_endHeight H right j = (j : ℝ) * H + offset := by
    cases right <;> simp [GroupMend_endHeight, offset, q]
    all_goals ring
  rcases lt_or_gt_of_ne hfq with hf | hf
  · left
    refine mem_iUnion.2 ⟨⟨j, hj⟩, ?_⟩
    rw [← ez, hOff]
    change pt _ _ ∈ rect x ((j : ℝ) * H + offset) a q
    exact pt_mem_rect hz.1 hz.2 (by nlinarith [mul_pos hH hf0'])
      (by dsimp [q]; nlinarith [mul_lt_mul_of_pos_right hf hH])
  · right
    refine mem_iUnion.2 ⟨⟨j, hj⟩, ?_⟩
    rw [← ez, hOff]
    change pt _ _ ∈ rect x ((j : ℝ) * H + offset + q) a q
    exact pt_mem_rect hz.1 hz.2 (by dsimp [q]; nlinarith [mul_lt_mul_of_pos_right hf hH])
      (by dsimp [q]; nlinarith [mul_lt_mul_of_pos_right hlow hH])

theorem GroupMend_end_effect {H a x : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right : Bool) {z : TwoTorus} (hz : z ∈ GroupMend_band x (x + a))
    (hrow : z ∈ rowsR H ↔ right = false)
    (hgrid : ∀ j : ℤ, z.2 ≠ ((((j : ℝ) * (H / 4) : ℝ)) : UnitAddCircle)) :
    let z' := GroupMend_endMap H a x right N z
    z'.1 = z.1 ∧ (z' ∈ rowsR H ↔ z ∈ rowsR H) ∧ (z' ∈ GroupMend_base H ↔ z ∉ GroupMend_base H) := by
  rcases GroupMend_end_cover hH hN right hz hrow hgrid with h | h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hi' : z + pt 0 (H / 4) ∈ rect x (GroupMend_endHeight H right i.val + H / 4) a (H / 4) :=
      GroupMend_rect_up _ hi
    have e := GroupMend_endRect_colors hH hN right false i.val (by simpa using hi)
    have e' := GroupMend_endRect_colors hH hN right true i.val (by simpa using hi')
    dsimp only [GroupMend_endMap]
    rw [ex_left h]
    refine ⟨by simp [pt], e'.1.trans e.1.symm, ?_⟩
    rw [e'.2]
    cases right <;> simp_all only [Bool.true_eq_false, Bool.false_eq_true, iff_true, iff_false,
      not_true_eq_false, not_false_eq_true, iff_self]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hi' : z - pt 0 (H / 4) ∈ rect x (GroupMend_endHeight H right i.val) a (H / 4) := by
      simpa only [add_sub_cancel_right] using GroupMend_rect_down (H / 4) hi
    have e := GroupMend_endRect_colors hH hN right true i.val (by simpa using hi)
    have e' := GroupMend_endRect_colors hH hN right false i.val (by simpa using hi')
    have hn : z ∉ GroupMend_endLower H a x right N := by
      intro hz'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
      have e'' := GroupMend_endRect_colors hH hN right false j.val (by simpa using hj)
      cases right <;> simp_all only [Bool.true_eq_false, Bool.false_eq_true, iff_true, iff_false]
    dsimp only [GroupMend_endMap]
    rw [ex_right hn h]
    refine ⟨by simp [pt], e'.1.trans e.1.symm, ?_⟩
    rw [e'.2]
    cases right <;> simp_all only [Bool.true_eq_false, Bool.false_eq_true, iff_true, iff_false,
      not_true_eq_false, not_false_eq_true, iff_self]

end TwoThirds
