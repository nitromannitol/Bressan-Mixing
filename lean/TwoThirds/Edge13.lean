import TwoThirds.Edge12

/-! # Lemma 3.1, Step 2: the end of the halvings (tex 288, "When `d = p`, the rectangles form a
prepared column of width `b`"; "The distances `d/2` add up to `D - p`"). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- Agreement on the two columns of squares `[x, x + s] × [qs, qs + s]` and
`[x + s, x + 2s] × [qs, qs + s]`, `q < K`, `Ks = 1`, is agreement on the column `[x, x + 2s]`:
the rest is a finite union of lines. -/
theorem Edge_agree_grid {X A : Set TwoTorus} {x x' y s : ℝ} {K : ℕ} (hs : 0 < s) (hx : 0 ≤ x)
    (hx' : x' = x + s) (hy : y = x + 2 * s) (hy1 : y ≤ 1) (hK : (K : ℝ) * s = 1)
    (h : ∀ q < K, AgreeOn X A (rect x (q * s) s s) ∧ AgreeOn X A (rect x' (q * s) s s)) :
    AgreeOn X A (column x y) := by
  subst hx' hy
  refine measure_mono_null (fun w hw => ?_) (measure_union_null
    (measure_iUnion_null fun q : Fin K => measure_union_null (h q q.2).1 (h q q.2).2)
    (volume_lines (F := ({((x : ℝ) : UnitAddCircle), ((x + s : ℝ) : UnitAddCircle),
        ((x + 2 * s : ℝ) : UnitAddCircle)} : Set UnitAddCircle))
      (G := (fun k : ℕ => ((k * s : ℝ) : UnitAddCircle)) '' Iic K)
      (((finite_singleton _).insert _).insert _) ((finite_Iic _).image _)))
  obtain ⟨hwd, hwc⟩ := hw
  by_contra hl
  simp only [mem_union, mem_setOf_eq, not_or] at hl
  have f0 : w.1 ≠ ((x : ℝ) : UnitAddCircle) := fun e => hl.2.1 (by rw [e]; exact mem_insert _ _)
  have fs : w.1 ≠ ((x + s : ℝ) : UnitAddCircle) := fun e =>
    hl.2.1 (by rw [e]; exact mem_insert_of_mem _ (mem_insert _ _))
  have f2 : w.1 ≠ ((x + 2 * s : ℝ) : UnitAddCircle) := fun e =>
    hl.2.1 (by rw [e]; exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  have cr := Edge_col_rep hx hy1 hwc f0 f2
  obtain ⟨c, hc, hc1, hc2⟩ := Edge_exists_cell s (rep w.2) hs K (rep_mem _).1
    (by rw [hK]; exact (rep_mem _).2.le) fun k hk he => hl.2.2 ⟨k, hk, by
      show (((k : ℝ) * s : ℝ) : UnitAddCircle) = w.2
      rw [← he, coe_rep]⟩
  have hw' : w = pt (rep w.1) (rep w.2) := by simp [pt, coe_rep]
  have hne : rep w.1 ≠ x + s := fun e => fs (by rw [← e, coe_rep])
  apply hl.1
  refine mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have r1 : w ∈ rect x ((c : ℝ) * s) s s := by
      rw [hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    exact Or.inl ⟨hwd, r1⟩
  · have r1 : w ∈ rect (x + s) ((c : ℝ) * s) s s := by
      rw [hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    exact Or.inr ⟨hwd, r1⟩

/-- Tex 288, "When `d = p`, the rectangles form a prepared column of width `b`": after `L` halvings
with `m 2^L = 2M` (so `d_L = 2M u_L/2 = m u_L/2 = p`), every square of the grid of side `u_L/2` in
`[a - u_L, a]` is prepared, so the column `[a - u_L, a]`, `u_L = u/2^L`, is prepared. -/
theorem Edge_halvings_column {X : Set TwoTorus} {e a u : ℝ} {N M m L : ℕ} (hu : 0 < u)
    (ha : u / 2 ^ L ≤ a) (ha1 : a ≤ 1) (hN : (N : ℝ) * (u / 2) = 1) (hM : 0 < M)
    (hmL : m * 2 ^ L = 2 * M)
    (h : ∀ q < N * 2 ^ L, q % (2 * M) < m * 2 ^ L →
      AgreeOn X (stripes e) (rect (a - u / 2 ^ L) (q * (u / 2 ^ L / 2)) (u / 2 ^ L / 2) (u / 2 ^ L / 2)) ∧
      AgreeOn X (stripes e)
        (rect (a - u / 2 ^ L / 2) (q * (u / 2 ^ L / 2)) (u / 2 ^ L / 2) (u / 2 ^ L / 2))) :
    AgreeOn X (stripes e) (column (a - u / 2 ^ L) a) := by
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have hK : ((N * 2 ^ L : ℕ) : ℝ) * (u / 2 ^ L / 2) = 1 := by
    rw [← hN]; push_cast; field_simp
  exact Edge_agree_grid (by positivity) (by linarith) (by ring) (by ring) ha1 hK
    (fun q hq => h q hq (by rw [hmL]; exact Nat.mod_lt _ (by omega)))

/-- Tex 288, "The distances `d/2` add up to `D - p`": `∑_{j<L} M u/2^(j+1) = M u - M u/2^L`. -/
theorem Edge_shift_sum (M u : ℝ) : ∀ L : ℕ,
    ∑ j ∈ Finset.range L, M * (u / 2 ^ (j + 1)) = M * u - M * u / 2 ^ L
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, Edge_shift_sum M u L, pow_succ]
    ring

end TwoThirds
