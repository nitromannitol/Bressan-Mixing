import TwoThirds.EdgeInitialTiles
import TwoThirds.EdgeTraceArms

/-! # Provenance of the ordinary columns around the two cores -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The reserve is strictly left of the left arm or in the core. -/
theorem Edge_prep_x {k t : ℕ} {κ : ℝ}
    (hk : 3 ≤ k) (ha : Par.w k t + 2 * edgeP k t (k - 2) ≤ κ)
    (hb : κ + Par.w k t < 1) {z : TwoTorus}
    (hz : z ∈ Edge_preparedRegion k t κ) :
    (κ - Par.w k t - 2 * edgeP k t (k - 2) < rep z.1 ∧
      rep z.1 < κ - Par.w k t) ∨ κ ≤ rep z.1 ∧ rep z.1 ≤ κ + Par.w k t := by
  have hw := Edge_w_pos k t
  have hp : 0 < edgeP k t (k - 2) := by rw [Edge_P_eq]; positivity
  rcases hz with hz | hz
  · have hB := Edge_B_le k t 1 (by omega)
    have hcol := (mem_column_iff (by linarith : 0 ≤ κ + Par.w k t - edgeB k t 1) hb z).1 hz
    exact Or.inr ⟨by linarith [hcol.1], hcol.2⟩
  · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hrect⟩ := mem_iUnion₂.1 hi'
    have hi' := Finset.mem_range.1 hi
    have hp₁ : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
    have hpi := Edge_P_mono k t (show i + 1 ≤ k - 2 by omega)
    have hp₁i := Edge_P_mono k t (show 1 ≤ i + 1 by omega)
    have hx := Edge_rect_x (by linarith) (by linarith) hrect
    exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- On the ordinary left side, the good-tile test excludes all the reserve
squares that were already used in Step 1. -/
theorem Edge_prep_off_okL {k t : ℕ} {κ : ℝ} {z : TwoTorus}
    (hk : 3 ≤ k) (ha : Par.w k t + 2 * edgeP k t (k - 2) ≤ κ) (hb : κ + Par.w k t < 1)
    (hx : rep z.1 < κ - Par.w k t) (h : Edge_okL k t κ z) :
    z ∉ Edge_preparedRegion k t κ := by
  intro hz
  have hw := Edge_w_pos k t
  rcases hz with hz | hz
  · have hB := Edge_B_le k t 1 (by omega)
    have hp : 0 < edgeP k t (k - 2) := by rw [Edge_P_eq]; positivity
    have hcol := (mem_column_iff (by linarith : 0 ≤ κ + Par.w k t - edgeB k t 1) hb z).1 hz
    linarith [hcol.1, Edge_w_pos k t]
  · obtain ⟨i, hi, hit⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hrect⟩ := mem_iUnion₂.1 hit
    have hp : 0 < edgeP k t (i + 1) := by rw [Edge_P_eq]; positivity
    exact (h i (Finset.mem_range.1 hi)).1 (mem_iUnion₂.2 ⟨q, hq, Edge_rect_sub le_rfl
      (by linarith) le_rfl (by linarith) hrect⟩)

/-- The closed column agrees with its open interior up to its vertical
boundary lines, including when an endpoint is the seam. -/
theorem Edge_arm_column {a b : ℝ} {X Y : Set TwoTorus}
    (ha : 0 ≤ a) (hb : b ≤ 1) (h : AgreeOn X Y (Edge_armInterior a b)) :
    AgreeOn X Y (column a b) := by
  refine Edge_agree_lines ((finite_singleton (b : UnitAddCircle)).insert (a : UnitAddCircle)) h ?_
  rintro z ⟨x, hx, hxeq⟩
  by_cases hl : x = a
  · exact Or.inr (Or.inl (by simpa only [hl] using hxeq.symm))
  by_cases hr : x = b
  · exact Or.inr (Or.inr (mem_singleton_iff.2 (by simpa only [hr] using hxeq.symm)))
  have hl' : a < x := lt_of_le_of_ne hx.1 (Ne.symm hl)
  have hr' : x < b := lt_of_le_of_ne hx.2 hr
  left
  change a < rep z.1 ∧ rep z.1 < b
  rw [← hxeq, rep_coe_of_mem ⟨ha.trans hl'.le, hr'.trans_le hb⟩]
  exact ⟨hl', hr'⟩

/-- If the output has the wrong bit on a tile with positive area, the tile
must meet the part where the correct-color agreement was not certified. -/
theorem Edge_wrong_tile_observed {e : ℝ} {i j : ℕ} {X Y : Set TwoTorus} {P : TwoTorus → Prop}
    (he : 0 < e) (h : AgreeOn Y Xᶜ (Edge_tile e i j))
    (hgood : AgreeOn Y X {z | z ∈ Edge_tile e i j ∧ P z}) :
    ∃ z ∈ Edge_tile e i j, ¬ P z := by
  by_contra! hn
  have good : AgreeOn Y (if true then X else Xᶜ) (Edge_tile e i j) :=
    Edge_agree_mono hgood fun z hz => ⟨hz, hn z hz⟩
  have bad : AgreeOn Y (if false then X else Xᶜ) (Edge_tile e i j) := h
  exact Bool.false_ne_true (Edge_tile_bit_unique he bad good)

end TwoThirds
