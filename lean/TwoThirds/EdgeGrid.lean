import TwoThirds.EdgeStep3Hyp

/-! # Almost-everywhere statements on the `e/2` grid -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The lines of the square grid, as points of either circle factor. -/
def Edge_gridLines (e : ℝ) (N : ℕ) : Set UnitAddCircle :=
  (fun k : ℕ => ((k * (e / 2) : ℝ) : UnitAddCircle)) '' Iic N

theorem Edge_grid_ae {e : ℝ} {N : ℕ} (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) :
    ∀ᵐ z : TwoTorus, z.1 ∉ Edge_gridLines e N ∧ z.2 ∉ Edge_gridLines e N ∧
      ∃ i < N, ∃ j < N, z ∈ Edge_tile e i j := by
  have hfinite : (Edge_gridLines e N).Finite := (finite_Iic _).image _
  have hnon : ∀ᵐ z : TwoTorus, z.1 ∉ Edge_gridLines e N ∧ z.2 ∉ Edge_gridLines e N := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) (volume_lines hfinite hfinite)
    simpa only [mem_setOf_eq, not_and_or, not_not, mem_union] using hz
  filter_upwards [hnon] with z hz
  refine ⟨hz.1, hz.2, ?_⟩
  have existsTile (v : UnitAddCircle) (hv : v ∉ Edge_gridLines e N) :
      ∃ i < N, (i : ℝ) * (e / 2) < rep v ∧ rep v < i * (e / 2) + e / 2 := by
    apply Edge_exists_cell (e / 2) (rep v) (half_pos he) N (rep_mem v).1
    · rw [hN]
      exact (rep_mem v).2.le
    · intro i hi heq
      refine hv ⟨i, hi, ?_⟩
      change ((i * (e / 2) : ℝ) : UnitAddCircle) = v
      rw [← heq, coe_rep]
  obtain ⟨i, hi, hx⟩ := existsTile z.1 hz.1
  obtain ⟨j, hj, hy⟩ := existsTile z.2 hz.2
  refine ⟨i, hi, j, hj, ?_⟩
  rw [show z = pt (rep z.1) (rep z.2) by simp [pt, coe_rep]]
  exact pt_mem_rect hx.1 hx.2 hy.1 hy.2

/-- If a grid-aligned column is covered by agreeing tiles, the sets agree
on the whole column. The lines that bound the tiles have measure zero. -/
theorem Edge_agree_grid_column {e : ℝ} {N lo hi : ℕ} {X Y : Set TwoTorus}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (hb : hi ≤ N)
    (h : ∀ i j, lo ≤ i → i < hi → j < N → AgreeOn X Y (Edge_tile e i j)) :
    AgreeOn X Y (column (lo * (e / 2)) (hi * (e / 2))) := by
  have hall : ∀ᵐ z : TwoTorus, ∀ i j, lo ≤ i → i < hi → j < N → z ∈ Edge_tile e i j →
      (z ∈ X ↔ z ∈ Y) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hidx : lo ≤ i ∧ i < hi ∧ j < N
      · filter_upwards [Edge_ae_of_agree (h i j hidx.1 hidx.2.1 hidx.2.2)] with z hz
        exact fun _ _ _ => hz
      · exact Filter.Eventually.of_forall fun _ h₀ h₁ h₂ => (hidx ⟨h₀, h₁, h₂⟩).elim
  refine Edge_agree_of_ae ?_
  filter_upwards [Edge_grid_ae he hN, hall] with z hz ha hcol
  obtain ⟨hx, -, i, hiN, j, hjN, htile⟩ := hz
  have hlox : 0 ≤ (lo : ℝ) * (e / 2) := by positivity
  have hhix : (hi : ℝ) * (e / 2) ≤ 1 := by
    rw [← hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  have hne (i : ℕ) (hi : i ≤ N) : z.1 ≠ ((i * (e / 2) : ℝ) : UnitAddCircle) :=
    fun heq => hx ⟨i, hi, heq.symm⟩
  have hbounds := Edge_col_rep hlox hhix hcol (hne lo (by
    by_contra hn
    have hw : (hi : ℝ) * (e / 2) < (lo : ℝ) * (e / 2) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (show hi < lo by omega)) (half_pos he)
    obtain ⟨a, ⟨ha₀, ha₁⟩, _⟩ := hcol
    linarith)) (hne hi hb)
  have hgrid (i : ℕ) (hi : i < N) : (i : ℝ) * (e / 2) + e / 2 ≤ 1 := by
    have hcast : (i : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hi)
    rw [← hN]
    nlinarith [mul_le_mul_of_nonneg_right hcast (half_pos he).le]
  have hloc := ((Edge_mem_rect_box (by positivity) (hgrid i hiN)
    (by positivity) (hgrid j hjN) z).1 htile).1
  have hidx := Edge_idx_of_col (x0 := 0) (a := i) (lo := lo) (hi := hi) (half_pos he)
    (by simpa using hloc.1) (by simpa using hloc.2)
    (by simpa using hbounds.1) (by simpa using hbounds.2)
  exact ha i j hidx.1 hidx.2 hjN htile

end TwoThirds
