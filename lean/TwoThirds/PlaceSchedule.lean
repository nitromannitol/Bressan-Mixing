import TwoThirds.PlaceCompression
import TwoThirds.Sec4_CompressPair

/-! ## Each reserve is used by at most two adjacent pairs -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)
open scoped Classical

def Place_next (p : Segment × ℕ) : Segment × ℕ := (p.1,p.2+1)

def Place_pairs (G : Input) : List (Segment × ℕ) :=
  (Sec4_recutCells G).filter fun p => decide (p.2+1 < 2*p.1.n)

def Place_pairCost (k t : ℕ) (p : Segment × ℕ) : ℝ :=
  Sec4_reserveDistance k t p.1 p.2 + Sec4_reserveDistance k t p.1 (p.2+1)

def Place_spent (k t : ℕ) (G : Input) (n : Segment × ℕ → ℕ) : ℝ :=
  ((Sec4_recutCells G).map fun p => (n p : ℝ) * (2 * Par.w k t)).sum

def Place_increase (n m : Segment × ℕ → ℕ) (p : Segment × ℕ) (i j : ℕ) : Prop :=
  m p = n p + i ∧ m (Place_next p) = n (Place_next p) + j ∧
    ∀ q, q ≠ p → q ≠ Place_next p → m q = n q

def Place_capacity (k : ℕ) (ps : List (Segment × ℕ)) (n : Segment × ℕ → ℕ) : Prop :=
  ∀ q, n q ≤ (if q ∈ ps then 0 else 2 * Par.Lambda k) +
    (if q ∈ ps.map Place_next then 0 else 2 * Par.Lambda k)

variable {k J t i j : ℕ} {G : Input} {p : Segment × ℕ} {ps : List (Segment × ℕ)}
    {n m : Segment × ℕ → ℕ}

theorem Place_next_injective : Function.Injective Place_next := by
  rintro ⟨D,i⟩ ⟨E,j⟩ h
  simpa [Place_next] using h

theorem Place_distinct (p : Segment × ℕ) : p ≠ Place_next p := by
  intro e
  have h := congrArg Prod.snd e
  simp [Place_next] at h

theorem Place_pairs_mem :
    p ∈ Place_pairs G ↔ p.1 ∈ G ∧ p.2+1 < 2*p.1.n := by
  simp only [Place_pairs,List.mem_filter,Sec4_mem_recutCells,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

theorem Place_capacity.bounds (h : Place_capacity k (p::ps) n) :
    n p ≤ 2 * Par.Lambda k ∧ n (Place_next p) ≤ 2 * Par.Lambda k ∧
      ∀ q, n q ≤ 4 * Par.Lambda k := by
  refine ⟨?_,?_,fun q => ?_⟩
  · have e := h p
    simp at e
    split at e <;> omega
  · have e := h (Place_next p)
    simp at e
    split at e <;> omega
  · have e := h q
    split_ifs at e <;> omega

theorem Place_capacity.advance (h : Place_capacity k (p::ps) n) (hnd : (p::ps).Nodup)
    (hi : i ≤ 2 * Par.Lambda k) (hj : j ≤ 2 * Par.Lambda k)
    (he : Place_increase n m p i j) : Place_capacity k ps m := by
  have hp := (List.nodup_cons.mp hnd).1
  have hq : Place_next p ∉ ps.map Place_next :=
    (List.nodup_cons.mp (hnd.map Place_next_injective)).1
  intro q
  have e := h q
  simp only [List.map_cons,List.mem_cons] at e
  by_cases e₁ : q = p
  · subst q
    rw [he.1,if_neg hp]
    simp only [true_or, if_true, Place_distinct, false_or] at e
    split_ifs at e ⊢ <;> omega
  by_cases e₂ : q = Place_next p
  · subst q
    rw [he.2.1,if_neg hq]
    simp only [e₁,false_or,true_or,if_true] at e
    split_ifs at e ⊢ <;> omega
  rw [he.2.2 q e₁ e₂]
  simpa only [e₁,e₂,false_or] using e

theorem Place_increase.spent (hG : IsInput k t G) (hp : p ∈ Place_pairs G)
    (he : Place_increase n m p i j) :
    Place_spent k t G n + (↑(i+j) : ℝ) * (2 * Par.w k t) = Place_spent k t G m := by
  obtain ⟨hd,hj⟩ := Place_pairs_mem.mp hp
  have hp₁ : p ∈ Sec4_recutCells G := Sec4_mem_recutCells.mpr ⟨hd,by omega⟩
  have hp₂ : Place_next p ∈ Sec4_recutCells G := Sec4_mem_recutCells.mpr ⟨hd,hj⟩
  let L := (Sec4_recutCells G).toFinset
  have hsum (q : Segment × ℕ) (hq : q ∈ Sec4_recutCells G) (r : ℕ) :
      (∑ a ∈ L, if a = q then (r : ℝ) * (2 * Par.w k t) else 0) =
        r * (2 * Par.w k t) := by simp [L,hq]
  unfold Place_spent
  rw [← List.sum_toFinset _ (Sec4_recutCells_nodup hG),
      ← List.sum_toFinset _ (Sec4_recutCells_nodup hG), Nat.cast_add,add_mul,
      ← hsum p hp₁ i,← hsum _ hp₂ j,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q = p
  · subst q; simp [Place_distinct,he.1,add_mul]
  by_cases h' : q = Place_next p
  · subst q; simp [h,he.2.1,add_mul]
  simp [h,h',he.2.2 q h h']

theorem Place_pairCost_bound (hG : Sec4_GroupInput k t G) :
    ((Place_pairs G).map (Place_pairCost k t)).sum ≤ 2 * Sec4_reserveDistanceSum k t G := by
  let f (p : Segment × ℕ) := Sec4_reserveDistance k t p.1 p.2
  have hnd := (Sec4_recutCells_nodup hG.1).filter (fun p => decide (p.2+1 < 2*p.1.n))
  have bound (qs : List (Segment × ℕ)) (hn : qs.Nodup) (hs : qs ⊆ Sec4_recutCells G) :
      (qs.map f).sum ≤ Sec4_reserveDistanceSum k t G := by
    rw [← Sec4_recutCells_distance, ← List.sum_toFinset _ hn,
      ← List.sum_toFinset _ (Sec4_recutCells_nodup hG.1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun q hq => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hq))
    intro q hq _
    obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp (List.mem_toFinset.mp hq)
    have hw := Sec4_group_halfWidths hG hd
    unfold Sec4_reserveDistance
    linarith [(Sec4_dHalf_bounds hw hj.le).2.1,
      (Sec4_dHalf_bounds hw (by omega : q.2+1 ≤ 2*q.1.n)).2.1, Sec4_g_pos k t]
  have h₁ := bound (Place_pairs G) hnd (fun _ h => (List.mem_filter.mp h).1)
  have h₂ := bound ((Place_pairs G).map Place_next) (hnd.map Place_next_injective) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact Sec4_mem_recutCells.mpr (Place_pairs_mem.mp hp))
  rw [List.map_map] at h₂
  rw [two_mul]
  have he := add_le_add h₁ h₂
  rw [← List.sum_map_add] at he
  exact he

end TwoThirds
