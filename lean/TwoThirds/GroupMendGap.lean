import TwoThirds.GroupMendGrid

/-!
A short gap is mended by exchanging the two strips of width a immediately to the left of its
edges on ℒ, and the two strips immediately to their right on ℛ. The horizontal separation
is the gap width in either case.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The exchange of the four strips bordering a short gap. -/
def GroupMend_gapMap (H a X Y : ℝ) (z : TwoTorus) : TwoTorus :=
  if z ∈ rowsR H then swapColumns univ X Y a z
  else swapColumns univ (X - a) (Y - a) a z

theorem GroupMend_band_swap {x y a D : ℝ} (hx : 0 ≤ x) (hx' : x + a ≤ 1)
    (hD0 : 0 ≤ x + D) (hD1 : x + D + a ≤ 1) (hy : 0 ≤ y) (hy' : y + a ≤ 1)
    {z : TwoTorus} (hz0 : y < rep z.2) (hz1 : rep z.2 < y + a) :
    exchange (rect x y a a) (rect (x + D) y a a) (pt D 0) z =
      swapColumns univ x (x + D) a z := by
  have e0 : z ∈ rect x y a a ↔ x < rep z.1 ∧ rep z.1 < x + a := by
    rw [grp_rect_rep hx hx' hy hy']
    tauto
  have e1 : z ∈ rect (x + D) y a a ↔ x + D < rep z.1 ∧ rep z.1 < x + D + a := by
    rw [grp_rect_rep hD0 hD1 hy hy']
    tauto
  unfold exchange swapColumns
  simp only [e0, e1, mem_univ, true_and, add_sub_cancel_left]
  split_ifs <;> ext <;> simp [pt]

/-- A gap of width Y − X is mended at cost at most 20 times its width. -/
theorem GroupMend_gap_moves {H a X Y : ℝ} {M N : ℕ} (ha : 0 < a) (hM : 0 < M)
    (hH : H = 4 * (M : ℝ) * a) (hN : (N : ℝ) * H = 1)
    (hgap : a ≤ Y - X) (hx : 0 ≤ X - a) (hy : Y + a ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * (Y - X) ∧
      (∀ z ∉ column (X - a) (Y + a), compose ms z = z) ∧
      compose ms =ᵐ[volume] GroupMend_gapMap H a X Y := by
  let n := 4 * M * N
  let D := Y - X
  let b (i : Fin n) : ℝ := if (i.val / M) % 4 = 1 ∨ (i.val / M) % 4 = 2 then X else X - a
  let y (i : Fin n) : ℝ := (i : ℝ) * a
  let R (i : Fin n) := rect (b i) (y i) a a
  let R' (i : Fin n) := rect (b i + D) (y i) a a
  let C (i : Fin n) := closedRect (b i) (y i) (D + a) a
  have hn : (n : ℝ) * a = 1 := by dsimp [n]; push_cast; nlinarith [hN, congrArg (fun v : ℝ => N * v) hH]
  have hba (i : Fin n) : X - a ≤ b i := by dsimp [b]; split_ifs <;> linarith
  have hbb (i : Fin n) : b i ≤ X := by dsimp [b]; split_ifs <;> linarith
  have hby (i : Fin n) : b i + D + a ≤ Y + a := by dsimp [D]; linarith [hbb i]
  have hy0 (i : Fin n) : 0 ≤ y i := by dsimp [y]; positivity
  have hy1 (i : Fin n) : y i + a ≤ 1 := by
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    dsimp [y]; nlinarith [mul_le_mul_of_nonneg_right hi ha.le]
  have hsep (i j : Fin n) (hne : i ≠ j) : Disjoint (R i ∪ R' i) (R j ∪ R' j) :=
    disjoint_sup_right.2 ⟨disjoint_sup_left.2
      ⟨GroupMend_bands_disjoint ha hn hne _ _ _ _, GroupMend_bands_disjoint ha hn hne _ _ _ _⟩,
      disjoint_sup_left.2
      ⟨GroupMend_bands_disjoint ha hn hne _ _ _ _, GroupMend_bands_disjoint ha hn hne _ _ _ _⟩⟩
  have hstep (i : Fin n) : ∃ ms : List Move,
      (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * a * D ∧
      (∀ z ∉ C i, compose ms z = z) ∧ compose ms =ᵐ[volume] exchange (R i) (R' i) (pt D 0) :=
    (lemma_2_1 (b i) (y i) a a D ha ha le_rfl hgap
      (by linarith [hby i, hba i])).1
  obtain ⟨ms, hv, hc, hfix, hae⟩ := GroupMend_assemble R R' C (pt D 0) (20 * a * D) hsep
    (fun i z hz => add_mem_rect _ hz) (fun i z hz => by simpa [add_sub_cancel_right] using sub_mem_rect D hz)
    hstep
  refine ⟨ms, hv, hc.trans_eq (by nlinarith), ?_, ?_⟩
  · intro z hz
    exact hfix z fun i hzi => hz (GroupMend_closedRect_column (hba i) (by linarith [hby i]) hzi)
  · have e0 (i : Fin n) (z : TwoTorus) : z ∈ R i ↔
        (b i < rep z.1 ∧ rep z.1 < b i + a) ∧ y i < rep z.2 ∧ rep z.2 < y i + a :=
      grp_rect_rep (hx.trans (hba i)) (by linarith [hby i]) (hy0 i) (hy1 i)
    have e1 (i : Fin n) (z : TwoTorus) : z ∈ R' i ↔
        (b i + D < rep z.1 ∧ rep z.1 < b i + D + a) ∧ y i < rep z.2 ∧ rep z.2 < y i + a :=
      grp_rect_rep (by linarith [hba i]) ((hby i).trans hy) (hy0 i) (hy1 i)
    filter_upwards [hae, GroupMend_grid_cover ha hn] with z hzee hzgrid
    obtain ⟨i, hi0, hi1⟩ := hzgrid
    have hi1' : rep z.2 < y i + a := by dsimp [y]; linarith
    have hswap := GroupMend_band_swap (D := D) (hx.trans (hba i)) (by linarith [hby i])
      (by linarith [hba i]) ((hby i).trans hy) (hy0 i) (hy1 i) hi0 hi1'
    have hrow : z ∈ rowsR H ↔ (i.val / M) % 4 = 1 ∨ (i.val / M) % 4 = 2 :=
      GroupMend_band_rowsR ha hM hH hi0.le hi1
    have hgapMap : swapColumns univ (b i) (b i + D) a z = GroupMend_gapMap H a X Y z := by
      by_cases hzR : z ∈ rowsR H
      · simp [b, D, GroupMend_gapMap, hzR, hrow.1 hzR]
      · have hno := mt hrow.2 hzR
        have he : X - a + D = Y - a := by dsimp [D]; ring
        simp [b, hno, GroupMend_gapMap, hzR, he]
    change compose ms z = GroupMend_gapMap H a X Y z
    rw [← hgapMap, ← hswap]
    change compose ms z = exchange (R i) (R' i) (pt D 0) z
    by_cases hzB : z ∈ R i ∪ R' i
    · exact hzee.1 i hzB
    · rw [GroupMend_exchange_fix _ hzB]
      apply hzee.2
      intro j hzj
      obtain ⟨hj0, hj1⟩ : y j < rep z.2 ∧ rep z.2 < y j + a := by
        rcases hzj with hj | hj
        · exact ((e0 j z).1 hj).2
        · exact ((e1 j z).1 hj).2
      have hj0' : (j : ℝ) ≤ rep z.2 / a := (le_div_iff₀ ha).2 hj0.le
      have hj1' : rep z.2 / a < (j : ℝ) + 1 := (div_lt_iff₀ ha).2 (by dsimp [y] at *; linarith)
      have hi0' : (i : ℝ) ≤ rep z.2 / a := (le_div_iff₀ ha).2 hi0.le
      have hi1'' : rep z.2 / a < (i : ℝ) + 1 := (div_lt_iff₀ ha).2 hi1
      have hij : i = j := Fin.ext (nat_eq_of_near hi0' hi1'' hj0' hj1')
      exact hzB (hij ▸ hzj)

end TwoThirds
