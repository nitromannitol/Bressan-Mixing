import Mathlib

/-! # The sum of the dyadic bounds for completed intervals -/

namespace Bressan.TwoDirections.Stretch
open Set

private theorem sum_min_dyadic (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (b^2 / (2:ℝ)^j) ≤ 4*b := by
  let F (x : ℝ) := if x ≤ b then x else 4*b - 2*b^2/x
  have step (x : ℝ) (hx : 0 < x) : F x + min x (b^2/x) ≤ F (x*2) := by
    by_cases h₂ : x*2 ≤ b
    · have h₁ : x ≤ b := by linarith
      simp only [F, if_pos h₁, if_pos h₂]
      linarith [min_le_left x (b^2/x)]
    · by_cases h₁ : x ≤ b
      · simp only [F, if_pos h₁, if_neg h₂]
        have hbb := mul_le_mul_of_nonneg_right (le_of_not_ge h₂) hb
        have hxx := mul_le_mul_of_nonneg_right h₁ hx.le
        have h : 2*b^2 / (x*2) ≤ 4*b - 2*x := by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith
        linarith [min_le_left x (b^2/x)]
      · simp only [F, if_neg h₁, if_neg h₂]
        have h : 2*b^2/(x*2) = b^2/x := by ring
        rw [h, show 2*b^2/x = 2*(b^2/x) by ring]
        linarith [min_le_right x (b^2/x)]
  have h : ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (b^2/(2:ℝ)^j) ≤ F (2^a) := by
    induction a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, F]
      split_ifs with h
      · norm_num
      · simp only [div_one]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb]
    | succ a ih =>
      rw [Finset.sum_range_succ, pow_succ]
      exact (add_le_add ih le_rfl).trans (step ((2:ℝ)^a) (pow_pos (by norm_num) _))
  refine h.trans ?_
  dsimp [F]
  split_ifs with h
  · linarith
  · linarith [show 0 ≤ 2*b^2/(2:ℝ)^a by positivity]

theorem sum_min_cells (a : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (3000 * σ^2 / (2:ℝ)^j) ≤ 220 * σ := by
  calc ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (3000 * σ^2 / (2:ℝ)^j)
      ≤ ∑ j ∈ Finset.range a, min ((2:ℝ)^j) ((55*σ)^2 / (2:ℝ)^j) := by
          refine Finset.sum_le_sum fun j _ => min_le_min_left _ ?_
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg σ]
    _ ≤ 4*(55*σ) := sum_min_dyadic a (by positivity)
    _ = 220*σ := by ring

end Bressan.TwoDirections.Stretch
