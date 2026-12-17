import TwoThirds.EdgeStep3Pair

/-! # Lemma 3.1, Step 3: the moves on the tiles (tex 296-298).

* `Edge_fin_tile`: a finish of an arm acts on the tiles right of it as `Edge_q_fin`. The image
  agrees with the set moved down by `H/2 = M e/2`, so the tile `(i, j)` receives the content of the
  tile `(i, j + M)`, with `X0` and `X0ᶜ` exchanged.
* `Edge_F_shift_H`: `F = A_τ` is invariant under the shift by `H_t/2`, so the cores stay finished
  when a later finish of an arm moves them down by `H/2`. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- A finish moving the right part down by `s = M e/2`, on one tile: the content of the tile `(i, j+M)`
moves to `(i, j)`, and `X0` (antiperiodic under `s`) becomes `X0ᶜ`. -/
theorem Edge_fin_tile {Z Z' X0 : Set TwoTorus} {e s : ℝ} {M : ℕ}
    (hX : ∀ w, up s w ∈ X0 ↔ w ∉ X0) (hM : (M : ℝ) * (e / 2) = s) (i j : ℕ)
    (hA : AgreeOn Z' {z | up s z ∈ Z} (Edge_tile e i j)) (β : Prop)
    (hZ : (β → AgreeOn Z X0 (Edge_tile e i (j + M))) ∧
      (¬ β → AgreeOn Z X0ᶜ (Edge_tile e i (j + M)))) :
    (¬ β → AgreeOn Z' X0 (Edge_tile e i j)) ∧ (β → AgreeOn Z' X0ᶜ (Edge_tile e i j)) := by
  refine ⟨fun hb => Edge_agree_of_ae ?_, fun hb => Edge_agree_of_ae ?_⟩
  · filter_upwards [Edge_ae_of_agree hA, Edge_ae_up s (Edge_ae_of_agree (hZ.2 hb))]
      with z a1 a2 hz
    have h1 := a1 hz
    have h2 := a2 (Edge_up_tile hM i j hz)
    rw [h1, h2, mem_compl_iff, hX, not_not]
  · filter_upwards [Edge_ae_of_agree hA, Edge_ae_up s (Edge_ae_of_agree (hZ.1 hb))]
      with z a1 a2 hz
    have h1 := a1 hz
    have h2 := a2 (Edge_up_tile hM i j hz)
    rw [h1, h2, hX, mem_compl_iff]

set_option exponentiation.threshold 1000 in
/-- `H_t/2` is a multiple of `τ` for `t < J`: the move up by `H_t/2` maps `F = A_τ` to itself. -/
theorem Edge_F_shift_H (k J t : ℕ) (ht : t < J) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, J + Par.Q k = t + n + 1 := ⟨J + Par.Q k - t - 1, by omega⟩
  have hj : Par.H k t / 2 =
      (((2 ^ n * 2 ^ k * (2 ^ 24 * 2 ^ k) ^ 11 : ℕ) : ℤ) : ℝ) * Par.tau k J := by
    simp only [Par.tau]
    rw [hn]
    simp only [Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow, pow_add]
    push_cast
    field_simp
    ring
  have hM : Par.tau k J * ((2 ^ (t + n + 1) * 2 ^ k * 2 ^ k * (2 ^ 24 * 2 ^ k) ^ 11 : ℕ) : ℝ) = 1 := by
    simp only [Par.tau]
    rw [hn]
    simp only [Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow, pow_add]
    push_cast
    field_simp <;> norm_num
  simp only [Par.F]
  rw [hj]
  exact Edge_up_stripes hM _ z

end TwoThirds
