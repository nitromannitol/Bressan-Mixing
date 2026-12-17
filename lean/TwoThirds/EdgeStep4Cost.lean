import TwoThirds.EdgeStep4Cover

/-! # Cost of the squares covering one band in Step 4 -/

noncomputable section

namespace TwoThirds

/-- The area of the squares covering one band is at most the height times
the side of a square, plus two squares for the ends of the band. -/
theorem Edge_bandSquares_area (x y n blocks height : ℕ) (tile : ℝ) :
    ((Edge_bandSquares x y n blocks height).map
      (fun q => ((2 : ℝ) ^ q.2.2 * tile) ^ 2)).sum ≤
      ((height : ℝ) * tile) * ((2 : ℝ) ^ n * tile) + 2 * ((2 : ℝ) ^ n * tile) ^ 2 := by
  have hm : ∀ (s : List ℕ), ((s.map (fun _ => ((2 : ℝ) ^ n * tile) ^ 2))).sum =
      (s.length : ℝ) * ((2 : ℝ) ^ n * tile) ^ 2 := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  have hmul : ((height / (2 ^ n) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ height := by
    exact_mod_cast Nat.div_mul_le_self height (2 ^ n)
  have ht := mul_le_mul_of_nonneg_right hmul (sq_nonneg tile)
  unfold Edge_bandSquares
  rw [List.map_map]
  change ((List.range (height / 2 ^ n + 2)).map (fun _ => ((2 : ℝ) ^ n * tile) ^ 2)).sum ≤ _
  rw [hm, List.length_range]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ n)]

/-- In a repeated band, the ratio of unit height to spacing is the number
of periods. Its area bound is therefore the per-band bound divided by the
spacing. -/
theorem Edge_repeat_area {nr : ℕ} {p D S : ℝ} (hD : 0 < D) (hN : (nr : ℝ) * D = 1)
    (hS : 0 ≤ S) (hp : S ≤ p) :
    (nr : ℝ) * (p * S + 2 * S ^ 2) ≤ 3 * S * p / D := by
  have hS2 : S ^ 2 ≤ S * p := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hp hS
  have hn : (nr : ℝ) = 1 / D := (eq_div_iff hD.ne').2 hN
  rw [hn, one_div, mul_comm D⁻¹, ← div_eq_mul_inv]
  apply (div_le_div_iff_of_pos_right hD).2
  linarith

end TwoThirds
