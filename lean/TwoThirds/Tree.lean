import TwoThirds.Statements

/-!
# The arithmetic of Step 1 of Section 3.6

Step 1 of Section 3.6 of the paper: on a segment of a group with `n` cells, the active widths of
the cells of `G'`, of the sequences of Lemma 3.1 and of the sequences that finish the columns
`Y_j^±` add up to the active width of the segment. This is the computation behind (3.9), not
(3.9) itself, which is about all the children of `refine_t(𝒮)`.
-/

namespace TwoThirds

/-- A sum over `j < 2n` split into the pairs `2l, 2l + 1`. -/
theorem Tree_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ l ∈ Finset.range n, (f (2 * l) + f (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- `d_{2l+1} = b_l`. -/
theorem Tree_dHalf_odd (w : ℝ) (n : ℕ) (b : ℕ → ℝ) (l : ℕ) :
    dHalf w n b (2 * l + 1) = b l := by
  unfold dHalf
  rw [if_neg (by omega : ¬(2 * l + 1 = 0 ∨ 2 * l + 1 = 2 * n)),
    if_neg (by omega : ¬((2 * l + 1) % 2 = 0)), (by omega : (2 * l + 1 - 1) / 2 = l)]

/-- `d_{2l+2} = 3w/2`, except `d_{2n} = 0`. -/
theorem Tree_dHalf_even (w : ℝ) (n : ℕ) (b : ℕ → ℝ) (l : ℕ) :
    dHalf w n b (2 * l + 1 + 1) = if l + 1 = n then 0 else 3 * w / 2 := by
  unfold dHalf
  by_cases h : l + 1 = n
  · rw [if_pos (by omega : 2 * l + 1 + 1 = 0 ∨ 2 * l + 1 + 1 = 2 * n), if_pos h]
  · rw [if_neg (by omega : ¬(2 * l + 1 + 1 = 0 ∨ 2 * l + 1 + 1 = 2 * n)),
      if_pos (by omega : (2 * l + 1 + 1) % 2 = 0), if_neg h]

/-- `∑_{i=1}^{2n} d_i = ∑_l b_l + (n - 1) 3w/2`. -/
theorem Tree_sum_dHalf (w : ℝ) (n : ℕ) (b : ℕ → ℝ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (2 * n), dHalf w n b (j + 1) =
      ∑ l ∈ Finset.range n, b l + ((n : ℝ) - 1) * (3 * w / 2) := by
  rw [Tree_sum_range_two_mul (fun j => dHalf w n b (j + 1))]
  have hl : ∀ l ∈ Finset.range n,
      (fun j => dHalf w n b (j + 1)) (2 * l) + (fun j => dHalf w n b (j + 1)) (2 * l + 1) =
        b l + (if l + 1 = n then (0 : ℝ) else 3 * w / 2) := by
    intro l _
    show dHalf w n b (2 * l + 1) + dHalf w n b (2 * l + 1 + 1) = _
    rw [Tree_dHalf_odd, Tree_dHalf_even]
  rw [Finset.sum_congr rfl hl, Finset.sum_add_distrib]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ (fun l => if l + 1 = n' + 1 then (0 : ℝ) else 3 * w / 2), if_pos rfl]
  have hc : ∀ l ∈ Finset.range n',
      (if l + 1 = n' + 1 then (0 : ℝ) else 3 * w / 2) = 3 * w / 2 := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The arithmetic of Step 1 of Section 3.6 (`step_1_arithmetic`); not (3.9) itself. -/
theorem step_1_arithmetic_holds : step_1_arithmetic := by
  intro ρ w g n b hn
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [Tree_sum_dHalf w n b hn]
  push_cast
  ring

end TwoThirds
