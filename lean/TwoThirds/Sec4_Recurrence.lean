import TwoThirds.CostArith
import TwoThirds.Sec4_Arith

/-!
# Geometric sums of the counts in Section 4

The numbers of segments and groups each satisfy a recurrence with new finish calls and
splits. Because the length scale halves at the next index, summing the recurrence costs
one copy of the splits and two copies of the entries. The base case includes the root.
-/

noncomputable section

namespace TwoThirds

/-- The geometric counting argument for either step size in Section 4. -/
theorem Sec4_geometric_count (J : ℕ) (scale entries splits count : ℕ → ℝ)
    (hscale : ∀ t, 0 ≤ scale t) (hhalf : ∀ t, scale (t + 1) = scale t / 2)
    (hcount : ∀ t, 0 ≤ count t) (hsplit : ∀ t, 0 ≤ splits t)
    (hbase : count 0 ≤ entries 0)
    (hstep : ∀ t, count (t + 1) ≤ count t + splits t + entries (t + 1)) :
    ∑ t ∈ Finset.range J, count t * scale t ≤
      2 * (∑ t ∈ Finset.range J, entries t * scale t) +
        ∑ t ∈ Finset.range J, splits t * scale t := by
  have hfinish (t : ℕ) :
      2 * (count (t + 1) * scale (t + 1)) ≤
        count t * scale t + splits t * scale t + 2 * (entries (t + 1) * scale (t + 1)) := by
    have h := mul_le_mul_of_nonneg_right (hstep t) (hscale t)
    rw [hhalf]
    linarith
  have hsum (n : ℕ) :
      (∑ t ∈ Finset.range n, count t * scale t) + 2 * (count n * scale n) ≤
        2 * (∑ t ∈ Finset.range (n + 1), entries t * scale t) +
          ∑ t ∈ Finset.range n, splits t * scale t := by
    induction n with
    | zero =>
      simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase (hscale 0))
        (by norm_num : (0 : ℝ) ≤ 2)
    | succ n ih =>
      simp only [Finset.sum_range_succ (n := n + 1)] at ⊢
      rw [Finset.sum_range_succ (f := fun t => count t * scale t),
        Finset.sum_range_succ (f := fun t => splits t * scale t)]
      linarith [hfinish n]
  cases J with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ (f := fun t => count t * scale t),
      Finset.sum_range_succ (f := fun t => splits t * scale t)]
    linarith [hsum n, mul_nonneg (hcount n) (hscale n), mul_nonneg (hsplit n) (hscale n)]

/-- The retired width is charged to overfilled cells and the ends of the surviving runs. -/
theorem Sec4_retired_le (k J : ℕ) (entries heavy segments retired : ℕ → ℝ)
    (hh : ∀ t, 0 ≤ heavy t) (hs : ∀ t, 0 ≤ segments t) (hroot : segments 0 ≤ entries 0)
    (hseg : ∀ t, segments (t + 1) ≤ segments t + heavy t + entries (t + 1))
    (hret : ∀ t, retired t ≤ 3 * heavy t + 2 * segments t) :
    ∑ t ∈ Finset.range J, retired t * Par.rho k t ≤
      5 * (∑ t ∈ Finset.range J, heavy t * Par.rho k t) +
        4 * ∑ t ∈ Finset.range J, entries t * Par.rho k t := by
  have hp t := (Sec4_rho_pos k t).le
  have hs := Sec4_geometric_count J (Par.rho k) entries heavy segments hp (Sec4_rho_succ k)
    hs hh hroot hseg
  have he := Finset.sum_le_sum (s := Finset.range J) fun t _ =>
    mul_le_mul_of_nonneg_right (hret t) (hp t)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at he
  linarith

/-- The sum of group overheads is charged to entries and to the gaps that split a group. -/
theorem Sec4_groups_height_le (k J : ℕ) (entries largeGaps sequences : ℕ → ℝ)
    (hD : ∀ t, 0 ≤ largeGaps t) (hC : ∀ t, 0 ≤ sequences t)
    (hroot : sequences 0 ≤ entries 0)
    (hstep : ∀ t, sequences (t + 1) ≤ sequences t + largeGaps t + entries (t + 1)) :
    ∑ t ∈ Finset.range J, (sequences t + largeGaps t) * Par.H k t ≤
      2 * (∑ t ∈ Finset.range J, entries t * Par.H k t) +
        2 * ∑ t ∈ Finset.range J, largeGaps t * Par.H k t := by
  have h := Sec4_geometric_count J (Par.H k) entries largeGaps sequences
    (fun t => (Sec4_H_pos k t).le) (Sec4_H_succ k) hC hD hroot hstep
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

end TwoThirds
