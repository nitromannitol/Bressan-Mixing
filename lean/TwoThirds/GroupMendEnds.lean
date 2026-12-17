import TwoThirds.GroupMendGrid

/-!
At a span's left endpoint the middle two quarters of each period are exchanged. At its right
endpoint the last quarter of each period is exchanged with the first quarter of the next period.
The rectangles for the latter exchange may cross the torus seam.
-/

noncomputable section

open Set Filter MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

def GroupMend_endHeight (H : ℝ) (right : Bool) (i : ℕ) : ℝ :=
  (i : ℝ) * H + if right then -H / 4 else H / 4

def GroupMend_endLower (H a x : ℝ) (right : Bool) (N : ℕ) : Set TwoTorus :=
  ⋃ i : Fin N, rect x (GroupMend_endHeight H right i) a (H / 4)

def GroupMend_endUpper (H a x : ℝ) (right : Bool) (N : ℕ) : Set TwoTorus :=
  ⋃ i : Fin N, rect x (GroupMend_endHeight H right i + H / 4) a (H / 4)

/-- The vertical quarter-period exchange at one end of the span. -/
def GroupMend_endMap (H a x : ℝ) (right : Bool) (N : ℕ) (z : TwoTorus) : TwoTorus :=
  exchange (GroupMend_endLower H a x right N) (GroupMend_endUpper H a x right N) (pt 0 (H / 4)) z

theorem GroupMend_rect_up {x y w h : ℝ} (s : ℝ) {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z + pt 0 s ∈ rect x (y + s) w h := by
  obtain ⟨a, b, ⟨a0, a1⟩, ⟨b0, b1⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_add, add_zero]
  exact pt_mem_rect a0 a1 (by linarith) (by linarith)

theorem GroupMend_rect_down {x y w h : ℝ} (s : ℝ) {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z - pt 0 s ∈ rect x (y - s) w h := by
  obtain ⟨a, b, ⟨a0, a1⟩, ⟨b0, b1⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_sub, sub_zero]
  exact pt_mem_rect a0 a1 (by linarith) (by linarith)

theorem GroupMend_end_pairwise {H a x : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (right : Bool) {i j : Fin N} (hne : i ≠ j) :
    Disjoint (rect x (GroupMend_endHeight H right i) a (H / 2))
      (rect x (GroupMend_endHeight H right j) a (H / 2)) := by
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    apply rect_disjoint_gen (Or.inr ⟨?_, ?_⟩)
    · dsimp [GroupMend_endHeight]
      nlinarith [mul_le_mul_of_nonneg_right h' hH.le]
    · dsimp [GroupMend_endHeight]
      nlinarith [mul_le_mul_of_nonneg_right hj hH.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hH.le]
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    symm
    apply rect_disjoint_gen (Or.inr ⟨?_, ?_⟩)
    · dsimp [GroupMend_endHeight]
      nlinarith [mul_le_mul_of_nonneg_right h' hH.le]
    · dsimp [GroupMend_endHeight]
      nlinarith [mul_le_mul_of_nonneg_right hi hH.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hH.le]

/-- One endpoint is mended at cost at most twice the period H. -/
theorem GroupMend_end_moves {H a x : ℝ} {N : ℕ} (hH : 0 < H) (ha : 0 < a)
    (haH : a ≤ H / 4) (hN : (N : ℝ) * H = 1) (right : Bool) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 2 * H ∧
      (∀ z ∉ column x (x + a), compose ms z = z) ∧
      compose ms =ᵐ[volume] GroupMend_endMap H a x right N := by
  let q := H / 4
  let y (i : Fin N) := GroupMend_endHeight H right i
  let R (i : Fin N) := rect x (y i) a q
  let R' (i : Fin N) := rect x (y i + q) a q
  let C (i : Fin N) := closedRect x (y i) a (q + q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hN0 : (1 : ℝ) ≤ N := by
    have hn : N ≠ 0 := by rintro rfl; norm_num at hN
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hH1 : H ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hN0 hH.le]
  have hpairSub (i : Fin N) : R i ∪ R' i ⊆ rect x (y i) a (H / 2) := by
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨u, v, ⟨u0, u1⟩, ⟨v0, v1⟩, rfl⟩ := exists_of_mem_rect hz
      exact pt_mem_rect u0 u1 v0 (by dsimp [q] at *; linarith)
    · obtain ⟨u, v, ⟨u0, u1⟩, ⟨v0, v1⟩, rfl⟩ := exists_of_mem_rect hz
      exact pt_mem_rect u0 u1 (by linarith) (by dsimp [q] at *; linarith)
  have hsep (i j : Fin N) (hne : i ≠ j) : Disjoint (R i ∪ R' i) (R j ∪ R' j) :=
    (GroupMend_end_pairwise hH hN right (a := a) (x := x) hne).mono (hpairSub i) (hpairSub j)
  have hstep (i : Fin N) : ∃ ms : List Move,
      (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * q * q ∧
      (∀ z ∉ C i, compose ms z = z) ∧ compose ms =ᵐ[volume] exchange (R i) (R' i) (pt 0 q) :=
    (lemma_2_1 x (y i) q a q hq ha haH le_rfl (by dsimp [q]; linarith)).2
  obtain ⟨ms, hv, hc, hfix, hae⟩ := GroupMend_assemble R R' C (pt 0 q) (20 * q * q) hsep
    (fun _ _ hz => GroupMend_rect_up q hz)
    (fun i z hz => by simpa only [add_sub_cancel_right] using GroupMend_rect_down q hz)
    hstep
  have hcost : (N : ℝ) * (20 * q * q) = 5 * H / 4 := by
    dsimp [q]
    linear_combination (5 * H / 4) * hN
  refine ⟨ms, hv, hc.trans (by rw [hcost]; linarith), ?_, ?_⟩
  · intro z hz
    exact hfix z fun i hi => hz (GroupMend_closedRect_column le_rfl le_rfl hi)
  · filter_upwards [hae] with z hz
    change compose ms z = exchange (⋃ i, R i) (⋃ i, R' i) (pt 0 q) z
    by_cases h₁ : z ∈ ⋃ i, R i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h₁
      rw [hz.1 i (Or.inl hi), ex_left hi, ex_left h₁]
    · by_cases h₂ : z ∈ ⋃ i, R' i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h₂
        have hni : z ∉ R i := fun h => h₁ (mem_iUnion.2 ⟨i, h⟩)
        rw [hz.1 i (Or.inr hi), ex_right hni hi, ex_right h₁ h₂]
      · rw [ex_none h₁ h₂]
        exact hz.2 fun i h => h.elim (fun hl => h₁ (mem_iUnion.2 ⟨i, hl⟩))
          (fun hr => h₂ (mem_iUnion.2 ⟨i, hr⟩))

end TwoThirds
