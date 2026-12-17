import TwoThirds.PlaceExecute
import TwoThirds.PlaceOne

/-! ## Separation of the two active right reserves from untouched material -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t : ℕ} {G : Input} {p q : Segment × ℕ}

theorem Place_opposite (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) :
    Disjoint (Sec4_leftReserveColumn k t p) (Sec4_rightReserveColumn k t q) := by
  by_cases e : p = q
  · subst q
    obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
    obtain ⟨hx,hy⟩ := Place_bounds hG.1 hd hj
    obtain ⟨ha,hu,h₀,hv,hb⟩ := Place_geometry hk hG hd hj
    obtain ⟨_,_,_,_,_,_,hr,_⟩ := Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hd) hj
    have hg := Sec4_g_pos k t
    let a := Sec4_reserveLeft k t p.1 p.2
    let b := Sec4_reserveRight k t p.1 p.2
    have hab : a + Par.g k t < b := by unfold a b; linarith
    have ha₀ : 0 ≤ a := hx.trans ha
    have hb₁ : b + Par.g k t < 1 := hr.trans_le hy
    rw [Set.disjoint_left]
    intro z hl hr'
    have hl' := (Sec4_column_rep_iff ha₀ (by linarith : a + Par.g k t < 1) z).mp hl
    have hr'' := (Sec4_column_rep_iff (by linarith : 0 ≤ b) hb₁ z).mp hr'
    exact (not_le_of_gt hab) (hr''.1.trans hl'.2)
  exact (Sec4_reserves_disjoint hk hG hp hq e).mono subset_union_left subset_union_right

theorem Place_zone_left (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (hp : p ∈ Place_pairs G) (hq : q ∈ Sec4_recutCells G) :
    Sec4_leftReserveColumn k t q ⊆ (PlaceZone k t p)ᶜ := by
  intro z hz h
  rcases h with h|h
  · exact Set.disjoint_left.mp (Place_opposite hk hG hq (List.mem_filter.mp hp).1) hz h
  · exact Set.disjoint_left.mp (Place_opposite hk hG hq
      (p := q) (q := Place_next p) (Sec4_mem_recutCells.mpr (Place_pairs_mem.mp hp))) hz h

theorem Place_zone_gap (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (hp : p ∈ Place_pairs G) {r : Segment × Segment} (hr : r ∈ G.zip G.tail) :
    column (r.1.right k t) r.2.left ⊆ (PlaceZone k t p)ᶜ := by
  intro z hz h
  rcases h with h|h
  · exact Sec4_reserves_avoid_gap hk hG (List.mem_filter.mp hp).1 hr hz (.inr h)
  · exact Sec4_reserves_avoid_gap hk hG (p := Place_next p)
      (Sec4_mem_recutCells.mpr (Place_pairs_mem.mp hp)) hr hz (.inr h)

theorem Place_zone_right (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (hp : p ∈ Place_pairs G) (hq : q ∈ Sec4_recutCells G) (h₁ : q ≠ p)
    (h₂ : q ≠ Place_next p) : Sec4_rightReserveColumn k t q ⊆ (PlaceZone k t p)ᶜ := by
  intro z hz h
  rcases h with h|h
  · exact Set.disjoint_left.mp (Sec4_reserves_disjoint hk hG hq (List.mem_filter.mp hp).1 h₁)
      (.inr hz) (.inr h)
  · exact Set.disjoint_left.mp (Sec4_reserves_disjoint hk hG hq
      (Sec4_mem_recutCells.mpr (Place_pairs_mem.mp hp)) h₂) (.inr hz) (.inr h)

end TwoThirds
