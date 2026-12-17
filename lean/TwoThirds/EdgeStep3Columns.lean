import TwoThirds.EdgeStep3Selection
import TwoThirds.EdgeStep3Finish

/-! # Columns preserved by the Step 3 subprograms -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- Unselected columns are preserved by a horizontal grid permutation, even
when they intersect the squares used to realize that permutation. -/
theorem Edge_exchange_agree_column {e : ℝ} {C N lo hi : ℕ} {Y Z : Set TwoTorus}
    {P : ℕ → ℕ → Prop} (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hhi : hi ≤ N)
    (h : ∀ᵐ z, ∀ i j, i < N → j < N → z ∈ Edge_tile e i j →
      (z ∈ Z ↔ z + Edge_mOff e C P i j ∈ Y))
    (hoff : ∀ i j, lo ≤ i → i < hi → j < N → ¬ P i j) :
    AgreeOn Z Y (column (lo * (e / 2)) (hi * (e / 2))) := by
  apply Edge_agree_grid_column he hN hhi
  intro i j hil hih hj
  refine Edge_agree_of_ae ?_
  filter_upwards [h] with z hz ht
  have hm := hz i j (hih.trans_le hhi) hj ht
  rwa [Edge_mOff_neg (hoff i j hil hih hj), add_zero] at hm

/-- The left exterior effect of a finish extends to columns whose boundary
touches the finish. The shared boundary is null. -/
theorem Edge_finish_agree_left {x a b : ℝ} {X Y Z : Set TwoTorus}
    (ha : 0 ≤ a) (hb : b ≤ x) (hx : x ≤ 1)
    (h : AgreeOn Z Y {z | 0 < rep z.1 ∧ rep z.1 < x}) (hY : AgreeOn Y X (column a b)) :
    AgreeOn Z X (column a b) :=
  Edge_agree_trans (Edge_agree_lines ((finite_singleton _).insert _) h
    fun z hz => Edge_column_left ha hb hx hz) hY

/-- On a column to its right, a finish carries a known pattern to its
vertical translate. The shared boundary is null. -/
theorem Edge_finish_agree_right {y a b d : ℝ} {X Y Z : Set TwoTorus}
    (hy : 0 ≤ y) (ha : y ≤ a) (hb : b ≤ 1)
    (h : AgreeOn Z {z | up d z ∈ Y} {z | y < rep z.1})
    (hY : AgreeOn Y X (column a b)) :
    AgreeOn Z {z | up d z ∈ X} (column a b) :=
  Edge_agree_trans (Edge_agree_lines ((finite_singleton _).insert _) h
    fun z hz => Edge_column_right hy ha hb hz)
    (Edge_agree_up d (fun _ => Iff.rfl) hY)

theorem Edge_finish_keep_right {y a b d : ℝ} {X Y Z : Set TwoTorus}
    (hy : 0 ≤ y) (ha : y ≤ a) (hb : b ≤ 1)
    (h : AgreeOn Z {z | up d z ∈ Y} {z | y < rep z.1})
    (hY : AgreeOn Y X (column a b)) (hX : ∀ z, up d z ∈ X ↔ z ∈ X) :
    AgreeOn Z X (column a b) := by
  exact Edge_agree_trans (Edge_finish_agree_right hy ha hb h hY)
    (Edge_agree_of_eq_on fun z _ => hX z)

end TwoThirds
