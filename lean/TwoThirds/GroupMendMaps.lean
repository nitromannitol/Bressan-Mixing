import TwoThirds.GroupMendGap
import TwoThirds.GroupMendEnds
import TwoThirds.GroupMendRead
import TwoThirds.SlideAeBijProof

/-!
The model maps of the mends are involutions supported inside the horizontal intervals used by
their half turns. This allows the almost-everywhere map specifications to be used as reading rules
for transported sets.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_rep_add {z : UnitAddCircle} {d : ℝ} (h0 : 0 ≤ rep z + d)
    (h1 : rep z + d < 1) : rep (z + (d : UnitAddCircle)) = rep z + d := by
  conv_lhs => rw [← coe_rep z, ← AddCircle.coe_add]
  exact rep_coe_of_mem ⟨h0, h1⟩

theorem GroupMend_rep_sub {z : UnitAddCircle} {d : ℝ} (h0 : 0 ≤ rep z - d)
    (h1 : rep z - d < 1) : rep (z - (d : UnitAddCircle)) = rep z - d := by
  conv_lhs => rw [← coe_rep z, ← AddCircle.coe_sub]
  exact rep_coe_of_mem ⟨h0, h1⟩

theorem GroupMend_exchange_involutive {R R' : Set TwoTorus} {d : TwoTorus}
    (hdis : Disjoint R R') (hf : ∀ z ∈ R, z + d ∈ R') (hb : ∀ z ∈ R', z - d ∈ R) :
    Function.Involutive (exchange R R' d) := by
  intro z
  by_cases hz : z ∈ R
  · have hz' := hf z hz
    rw [ex_left hz, ex_right (disjoint_right.1 hdis hz') hz', add_sub_cancel_right]
  · by_cases hz' : z ∈ R'
    · rw [ex_right hz hz', ex_left (hb z hz'), sub_add_cancel]
    · simp only [ex_none hz hz']

theorem GroupMend_swap_bands {x y a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x + a ≤ y)
    (hy : y + a ≤ 1) :
    let L := GroupMend_band x (x + a)
    let R := GroupMend_band y (y + a)
    (∀ z ∈ L, z + pt (y - x) 0 ∈ R) ∧ (∀ z ∈ R, z - pt (y - x) 0 ∈ L) := by
  dsimp only
  constructor
  · intro z hz
    change y < rep (z.1 + ((y - x : ℝ) : UnitAddCircle)) ∧
      rep (z.1 + ((y - x : ℝ) : UnitAddCircle)) < y + a
    rw [GroupMend_rep_add (by linarith [hz.1]) (by linarith [hz.2])]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro z hz
    change x < rep (z.1 - ((y - x : ℝ) : UnitAddCircle)) ∧
      rep (z.1 - ((y - x : ℝ) : UnitAddCircle)) < x + a
    rw [GroupMend_rep_sub (by linarith [hz.1]) (by linarith [hz.2, hxy, hy, hx])]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem GroupMend_swap_eq_exchange (x y a : ℝ) (z : TwoTorus) :
    swapColumns univ x y a z =
      exchange (GroupMend_band x (x + a)) (GroupMend_band y (y + a)) (pt (y - x) 0) z := by
  unfold swapColumns exchange GroupMend_band
  simp only [mem_univ, true_and, mem_setOf_eq]
  split_ifs <;> ext <;> simp [pt]

theorem GroupMend_gapMap_involutive {H a X Y : ℝ} (ha : 0 < a)
    (hx : 0 ≤ X - a) (hgap : a ≤ Y - X) (hy : Y + a ≤ 1) :
    Function.Involutive (GroupMend_gapMap H a X Y) := by
  have hb (x y : ℝ) (hx : 0 ≤ x) (hxy : x + a ≤ y) (hy : y + a ≤ 1) :
      Function.Involutive (swapColumns univ x y a) := by
    intro z
    simp only [GroupMend_swap_eq_exchange]
    obtain ⟨hf, hb⟩ := GroupMend_swap_bands ha.le hx hxy hy
    exact GroupMend_exchange_involutive (by
      rw [Set.disjoint_left]
      intro z hz hz'
      exact (not_lt.2 hxy) (hz'.1.trans hz.2)) hf hb z
  intro z
  have hRow (x y : ℝ) : swapColumns univ x y a z ∈ rowsR H ↔ z ∈ rowsR H := by
    unfold swapColumns rowsR
    split_ifs <;> rfl
  by_cases hr : z ∈ rowsR H
  · have hr' := (hRow X Y).2 hr
    simp only [GroupMend_gapMap, if_pos hr, if_pos hr']
    exact hb X Y (by linarith) (by linarith) hy z
  · have hr' := mt (hRow (X - a) (Y - a)).1 hr
    simp only [GroupMend_gapMap, if_neg hr, if_neg hr']
    exact hb (X - a) (Y - a) hx (by linarith) (by linarith) z

theorem GroupMend_gapMap_fix {H a X Y : ℝ} (_ha : 0 < a) (hgap : a ≤ Y - X)
    {z : TwoTorus} (hz : z ∉ GroupMend_band (X - a) (Y + a)) :
    GroupMend_gapMap H a X Y z = z := by
  have hz' : ¬ (X - a < rep z.1 ∧ rep z.1 < Y + a) := hz
  unfold GroupMend_gapMap swapColumns
  simp only [mem_univ, true_and]
  split_ifs <;> first | rfl | exact (hz' ⟨by linarith, by linarith⟩).elim

theorem GroupMend_endMap_fix {H a x : ℝ} (hx : 0 ≤ x) (hxa : x + a ≤ 1)
    (right : Bool) (N : ℕ) {z : TwoTorus} (hz : z ∉ GroupMend_band x (x + a)) :
    GroupMend_endMap H a x right N z = z := by
  have h (y q : ℝ) (hm : z ∈ rect x y a q) : False := by
    obtain ⟨u, v, hu, _, e⟩ := exists_of_mem_rect hm
    have hu' : rep z.1 = u := by
      rw [e]
      exact rep_coe_of_mem ⟨by linarith [hu.1], hu.2.trans_le hxa⟩
    exact hz ⟨by rw [hu']; exact hu.1, by rw [hu']; exact hu.2⟩
  apply ex_none
  · intro hm
    obtain ⟨_, hu⟩ := mem_iUnion.1 hm
    exact h _ _ hu
  · intro hm
    obtain ⟨_, hu⟩ := mem_iUnion.1 hm
    exact h _ _ hu

theorem GroupMend_endMap_involutive {H a x : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right : Bool) : Function.Involutive (GroupMend_endMap H a x right N) := by
  let q := H / 4
  let y (i : Fin N) := GroupMend_endHeight H right i
  let R (i : Fin N) := rect x (y i) a q
  let R' (i : Fin N) := rect x (y i + q) a q
  have hsub (i : Fin N) : R i ∪ R' i ⊆ rect x (y i) a (H / 2) := by
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨u, v, ⟨u0, u1⟩, ⟨v0, v1⟩, rfl⟩ := exists_of_mem_rect hz
      exact pt_mem_rect u0 u1 v0 (by dsimp [q] at *; linarith)
    · obtain ⟨u, v, ⟨u0, u1⟩, ⟨v0, v1⟩, rfl⟩ := exists_of_mem_rect hz
      exact pt_mem_rect u0 u1 (by dsimp [q] at *; linarith) (by dsimp [q] at *; linarith)
  change Function.Involutive (exchange (⋃ i, R i) (⋃ i, R' i) (pt 0 q))
  refine GroupMend_exchange_involutive ?_ ?_ ?_
  · rw [Set.disjoint_left]
    intro z h h'
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    by_cases he : i = j
    · subst j
      have hH1 : H ≤ 1 := by
        have hj1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from Nat.zero_lt_of_lt i.isLt)
        nlinarith [mul_le_mul_of_nonneg_right hj1 hH.le]
      have hdis : Disjoint (R i) (R' i) :=
        rect_disjoint_gen (Or.inr ⟨le_rfl, by dsimp [q]; linarith⟩)
      exact disjoint_left.1 hdis hi hj
    · exact disjoint_left.1 (GroupMend_end_pairwise hH hN right he)
        (hsub i (Or.inl hi)) (hsub j (Or.inr hj))
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, GroupMend_rect_up q hi⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, by simpa only [add_sub_cancel_right] using GroupMend_rect_down q hi⟩

theorem GroupMend_image_read {ms : List Move} (hv : ∀ μ ∈ ms, μ.Valid)
    (hi : ∀ᵐ z : TwoTorus, compose ms (compose ms z) = z) (X : Set TwoTorus) :
    ∀ᵐ z : TwoTorus, z ∈ compose ms '' X ↔ compose ms z ∈ X := by
  let bad := {z : TwoTorus | compose ms (compose ms z) ≠ z}
  have hbad : volume bad = 0 := ae_iff.1 hi
  have hbad' := (compose_aeBij' ms hv).2 _ hbad
  filter_upwards [hi, measure_eq_zero_iff_ae_notMem.1 hbad'] with z hz hz'
  constructor
  · rintro ⟨p, hp, hpz⟩
    by_contra! hnp
    have hbp : p ∈ bad := fun h => hnp (by simpa only [← hpz, h] using hp)
    exact hz' ⟨p, hbp, hpz⟩
  · intro hx
    exact ⟨compose ms z, hx, hz⟩

end TwoThirds
