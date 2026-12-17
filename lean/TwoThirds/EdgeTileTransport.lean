import TwoThirds.EdgeStep2Area
import TwoThirds.EdgeTraceGrid

/-! # Transport of tile patterns by the exact exchanges in Step 2 -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes)

theorem Edge_intTile_nat (e : ℝ) (i j : ℕ) :
    Edge_intTile e i j = Edge_tile e i j := by simp [Edge_intTile, Edge_tile]

/-- One fine tile contains an integral number of periods of the final stripes. -/
theorem Edge_F_tile_scale (k J t : ℕ) (ht : t < J) :
    ∃ M : ℕ, 0 < M ∧ Par.e k t / 2 = (M : ℝ) * Par.tau k J := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, J + Par.Q k = t + n + 1 := ⟨J + Par.Q k - t - 1, by omega⟩
  let M : ℕ := 2 ^ n * (2 ^ 24 * 2 ^ k) ^ 4
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  simp only [M, Par.e, Par.tau]
  rw [hn]
  simp only [Par.w, Par.K, Par.rho, Par.H, Par.m, one_div, inv_pow, pow_add]
  push_cast
  field_simp <;> ring

set_option exponentiation.threshold 300 in
theorem Edge_F_unit_scale (k J : ℕ) :
    ∃ N : ℕ, 0 < N ∧ Par.tau k J * (N : ℝ) = 1 := by
  refine ⟨2 ^ (J + Par.Q k) * 2 ^ k * 2 ^ k * (2 ^ 24 * 2 ^ k) ^ 11, by positivity, ?_⟩
  simp only [Par.tau, Par.w, Par.K, Par.rho, Par.H, Par.m, one_div, inv_pow]
  push_cast
  field_simp <;> ring

/-- Integer translations by multiples of the tile height leave the final
stripe pattern unchanged. -/
theorem Edge_F_tile_period (k J t : ℕ) (ht : t < J) (a b : ℤ) (z : TwoTorus) :
    z + pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2)) ∈ Par.F k J ↔ z ∈ Par.F k J := by
  obtain ⟨M, -, hM⟩ := Edge_F_tile_scale k J t ht
  obtain ⟨N, -, hN⟩ := Edge_F_unit_scale k J
  have he : z + pt ((a : ℝ) * (Par.e k t / 2)) ((b : ℝ) * (Par.e k t / 2)) =
      up (((b * (M : ℤ) : ℤ) : ℝ) * Par.tau k J)
        (z + pt ((a : ℝ) * (Par.e k t / 2)) 0) := by
    rw [Edge_up_pt, add_assoc, ← pt_add, add_zero, zero_add, hM]
    push_cast
    ring_nf
  rw [he, Par.F, Edge_up_stripes hN, Edge_stripes_addx]

end TwoThirds
