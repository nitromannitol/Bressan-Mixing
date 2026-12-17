import TwoThirds.GroupMendParallel
import TwoThirds.SlideGroup

/-!
The horizontal bands of the group mends tile each quarter-period of the checkerboard. We use
open rectangles and omit their finitely many horizontal boundary lines.
-/

noncomputable section

open Set Filter MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem GroupMend_closedRect_column {x y w h l r : ℝ} (hl : l ≤ x) (hr : x + w ≤ r) :
    closedRect x y w h ⊆ column l r := by
  intro z hz
  obtain ⟨u, v, hu, _, rfl⟩ := exists_of_mem_closedRect hz
  exact ⟨u, ⟨hl.trans hu.1, hu.2.trans hr⟩, rfl⟩

theorem GroupMend_quarter_rowsR {H y : ℝ} (hH : 0 < H) (k : ℕ)
    (hy0 : (k : ℝ) * (H / 4) ≤ y) (hy1 : y < (k + 1 : ℝ) * (H / 4)) :
    (1 / 4 ≤ Int.fract (y / H) ∧ Int.fract (y / H) < 3 / 4) ↔ k % 4 = 1 ∨ k % 4 = 2 := by
  let q := k / 4
  let r := k % 4
  have hr : r < 4 := Nat.mod_lt _ (by norm_num)
  have hk : (k : ℝ) = (r : ℝ) + 4 * (q : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 4).symm
  have h0 : (q : ℝ) + r / 4 ≤ y / H := by
    rw [le_div_iff₀ hH]
    rw [hk] at hy0
    nlinarith
  have h1 : y / H < (q : ℝ) + (r + 1) / 4 := by
    rw [div_lt_iff₀ hH]
    rw [hk] at hy1
    nlinarith
  have hqr : (r : ℝ) + 1 ≤ 4 := by exact_mod_cast hr
  have hf := fract_eq_sub (y / H) q (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith)
  rw [hf]
  change (_ ∧ _) ↔ r = 1 ∨ r = 2
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with he | he | he | he
  · rw [he] at h1 ⊢
    norm_num at h1 ⊢
    intro hl
    linarith
  · rw [he] at h0 h1 ⊢
    norm_num at h0 h1 ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [he] at h0 h1 ⊢
    norm_num at h0 h1 ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [he] at h0 ⊢
    norm_num at h0 ⊢
    intro hl
    linarith

theorem GroupMend_band_rowsR {H a : ℝ} {M : ℕ} (ha : 0 < a) (hM : 0 < M)
    (hH : H = 4 * (M : ℝ) * a) {i : ℕ} {z : TwoTorus}
    (hy0 : (i : ℝ) * a ≤ rep z.2) (hy1 : rep z.2 < (i + 1 : ℝ) * a) :
    z ∈ rowsR H ↔ (i / M) % 4 = 1 ∨ (i / M) % 4 = 2 := by
  have hHM : H / 4 = (M : ℝ) * a := by rw [hH]; ring
  have hH0 : 0 < H := by rw [hH]; positivity
  have hd : (i : ℝ) = (i % M : ℕ) + (M : ℝ) * (i / M : ℕ) := by
    exact_mod_cast (Nat.mod_add_div i M).symm
  have hr : ((i % M : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.mod_lt i hM
  apply GroupMend_quarter_rowsR hH0 (i / M)
  · rw [hHM]
    rw [hd] at hy0
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i % M)) ha.le]
  · rw [hHM]
    rw [hd] at hy1
    nlinarith [mul_le_mul_of_nonneg_right hr ha.le]

theorem GroupMend_grid_cover {n : ℕ} {a : ℝ} (ha : 0 < a) (hn : (n : ℝ) * a = 1) :
    ∀ᵐ z : TwoTorus, ∃ i : Fin n, (i : ℝ) * a < rep z.2 ∧ rep z.2 < ((i : ℝ) + 1) * a := by
  let G : Set UnitAddCircle := range fun i : Fin (n + 1) => (((i : ℝ) * a : ℝ) : UnitAddCircle)
  have hG : G.Finite := finite_range _
  have hGN : volume {z : TwoTorus | z.2 ∈ G} = 0 := by
    simpa using (volume_lines (F := ∅) finite_empty hG)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hGN] with z hz
  have hz0 := (rep_mem z.2).1
  have hz1 := (rep_mem z.2).2
  let j := ⌊rep z.2 / a⌋₊
  have hy : 0 ≤ rep z.2 / a := div_nonneg hz0 ha.le
  have hj : j < n := (Nat.floor_lt hy).2 (by rw [div_lt_iff₀ ha, hn]; exact hz1)
  have h0 := (le_div_iff₀ ha).1 (Nat.floor_le hy)
  have h1 := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one (rep z.2 / a))
  refine ⟨⟨j, hj⟩, lt_of_le_of_ne h0 ?_, h1⟩
  intro he
  apply hz
  refine ⟨⟨j, by omega⟩, ?_⟩
  change (((j : ℝ) * a : ℝ) : UnitAddCircle) = z.2
  rw [he, coe_rep]

theorem GroupMend_bands_disjoint {n : ℕ} {a : ℝ} (ha : 0 < a) (hn : (n : ℝ) * a = 1)
    {i j : Fin n} (hij : i ≠ j) (x x' w w' : ℝ) :
    Disjoint (rect x ((i : ℝ) * a) w a) (rect x' ((j : ℝ) * a) w' a) := by
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h0 (k : Fin n) : 0 ≤ (k : ℝ) * a := by positivity
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact rect_disjoint_gen (Or.inr ⟨by nlinarith [mul_le_mul_of_nonneg_right h' ha.le],
      by nlinarith [mul_le_mul_of_nonneg_right hj ha.le, h0 i]⟩)
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact (rect_disjoint_gen (Or.inr ⟨by nlinarith [mul_le_mul_of_nonneg_right h' ha.le],
      by nlinarith [mul_le_mul_of_nonneg_right hi ha.le, h0 j]⟩)).symm

end TwoThirds
