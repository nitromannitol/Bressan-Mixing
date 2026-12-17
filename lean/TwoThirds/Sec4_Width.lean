import TwoThirds.Basic
import TwoThirds.Sec4_Input
import TwoThirds.Sec4_Tree
import TwoThirds.Tree

/-!
# Active widths of recursive refinements

The cells of a group at index `t` become twice as many cells at index `t + 1`. Their finished
half-widths are those of (3.8). A trimmed cell has two finish calls, whereas a retained segment
contributes edge calls, the calls on its reserves, and its cells in the next-index child. The
tree bookkeeping counts only refinement nodes, including when a program interleaves their moves
with ordinary moves.
-/

noncomputable section

namespace TwoThirds

/-- The segment of `G'` corresponding to a segment of `G`. -/
def Sec4_nextSegment (k t : ℕ) (D : Segment) : Segment :=
  ⟨D.left, 2 * D.n, fun j => dHalf (Par.w k t) D.n D.b (j + 1) + Par.g k t⟩

theorem Sec4_nextSegment_right (k t : ℕ) (D : Segment) :
    (Sec4_nextSegment k t D).right k (t + 1) = D.right k t := by
  simp only [Sec4_nextSegment, Segment.right, Sec4_rho_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The two ordinary halves of a cell are the two widths sent to `finish` when trimming it. -/
theorem Sec4_trimmedCell_width (k t : ℕ) (D : Segment) (j : ℕ) :
    (Par.rho k t / 2 - D.b j) + (Par.rho k t / 2 - D.b j) =
      Par.rho k t - 2 * D.b j := by ring

/-- The edge pairs of an odd run remove `6w` each, and every center supplies two reserves of
width `g`. Adding these widths to that of the next-index segment recovers the old width. -/
theorem Sec4_nextSegment_width (k t : ℕ) (D : Segment) (hn : Odd D.n) :
    activeWidth k (t + 1) [Sec4_nextSegment k t D] +
        ((D.n / 2 : ℕ) : ℝ) * (6 * Par.w k t) + (2 * D.n : ℕ) * (2 * Par.g k t) =
      activeWidth k t [D] := by
  have hn1 : 1 ≤ D.n := by obtain ⟨a, ha⟩ := hn; omega
  have hn2 : ((D.n / 2 : ℕ) : ℝ) = ((D.n : ℝ) - 1) / 2 := by
    obtain ⟨a, ha⟩ := hn
    have hdiv : D.n / 2 = a := by omega
    rw [hdiv, ha]
    push_cast
    ring
  have h := step_1_arithmetic_holds (Par.rho k t) (Par.w k t) (Par.g k t) D.n D.b hn1
  simp only [activeWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Sec4_nextSegment, Sec4_rho_succ, hn2, Nat.cast_mul, Nat.cast_ofNat]
  have hsum :
      (∑ j ∈ Finset.range (2 * D.n),
        (Par.rho k t / 2 - 2 * (dHalf (Par.w k t) D.n D.b (j + 1) + Par.g k t))) =
      ∑ j ∈ Finset.range (2 * D.n),
        (Par.rho k t / 2 - 2 * dHalf (Par.w k t) D.n D.b (j + 1) - 2 * Par.g k t) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  exact h

theorem Sec4_cells_width_le {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    (S.map (fun D => (D.n : ℝ) * Par.rho k t)).sum ≤ 8 / 7 * activeWidth k t S := by
  rw [activeWidth, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro D hD
  have hcell : ∀ j ∈ Finset.range D.n, Par.rho k t ≤
      (8 / 7 : ℝ) * (Par.rho k t - 2 * D.b j) := by
    intro j hj
    linarith [((hS.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)).2.2]
  simpa only [Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum hcell

theorem Sec4_activeWidth_nonneg {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    0 ≤ activeWidth k t S := by
  have h := Sec4_cells_width_le hS
  have hp : 0 ≤ (S.map (fun D => (D.n : ℝ) * Par.rho k t)).sum := by
    apply List.sum_nonneg
    intro c hc
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hc
    exact mul_nonneg (Nat.cast_nonneg _) (Sec4_rho_pos k t).le
  linarith

theorem Sec4_S0_width (k : ℕ) : activeWidth k 0 (S0 k) = 1 := by
  simpa [S0, activeWidth, Segment.right, Finset.sum_const, nsmul_eq_mul] using Sec4_S0_right k

/-- The width carried by the immediate refinement calls of a body. -/
def Sec4_childWidth (k : ℕ) (body : List Sec4_Tree) : ℝ :=
  (body.map fun
    | .move _ => 0
    | .node t S _ => activeWidth k t S).sum

theorem Sec4_childWidth_append (k : ℕ) (a b : List Sec4_Tree) :
    Sec4_childWidth k (a ++ b) = Sec4_childWidth k a + Sec4_childWidth k b := by
  simp [Sec4_childWidth]

/-- Both exterior maps of a refinement, conditional on the child maps and the equality of widths. -/
theorem Sec4_Tree.propB_of_children (k t : ℕ) (S : Input) (body : List Sec4_Tree)
    (hsum : Sec4_childWidth k body = activeWidth k t S)
    (hmove : ∀ μ, .move μ ∈ body → ∀ z : Superexponential.TwoTorus,
      (0 < rep z.1 ∧ rep z.1 < spanLeft S) ∨ spanRight k t S < rep z.1 → μ.map z = z)
    (hchild : ∀ u T b, .node u T b ∈ body →
      spanLeft S ≤ spanLeft T ∧ spanRight k u T ≤ spanRight k t S ∧
        PropB k u T (Sec4_Tree.movesL b)) :
    PropB k t S (Sec4_Tree.movesL body) := by
  have hadd (a b : ℝ) (z : Superexponential.TwoTorus) : down a (down b z) = down (a + b) z := by
    simp [down, sub_sub, add_comm]
  unfold PropB
  rw [← hsum]
  clear hsum
  induction body with
  | nil => simp [Sec4_Tree.movesL, Sec4_childWidth, compose, down]
  | cons A rem ih =>
    have hrem := ih
      (fun μ hm => hmove μ (List.mem_cons_of_mem _ hm))
      (fun u T b hm => hchild u T b (List.mem_cons_of_mem _ hm))
    obtain ⟨hL, hR⟩ := hrem
    constructor
    · intro z hz hzl
      rw [Sec4_Tree.movesL, compose_append]
      cases A with
      | move μ =>
        rw [Sec4_Tree.moves, compose_cons, compose_nil, hmove μ List.mem_cons_self z (Or.inl ⟨hz, hzl⟩)]
        exact hL z hz hzl
      | node u T b =>
        obtain ⟨hspan, _, hB⟩ := hchild u T b List.mem_cons_self
        rw [Sec4_Tree.moves, hB.1 z hz (lt_of_lt_of_le hzl hspan)]
        exact hL z hz hzl
    · intro z hz
      rw [Sec4_Tree.movesL, compose_append]
      cases A with
      | move μ =>
        rw [Sec4_Tree.moves, compose_cons, compose_nil, hmove μ List.mem_cons_self z (Or.inr hz)]
        simpa [Sec4_childWidth] using hR z hz
      | node u T b =>
        obtain ⟨_, hspan, hB⟩ := hchild u T b List.mem_cons_self
        rw [Sec4_Tree.moves, hB.2 z (lt_of_le_of_lt hspan hz)]
        rw [hR (down (Par.V k * activeWidth k u T / 2) z) hz, hadd]
        simp only [Sec4_childWidth, List.map_cons, List.sum_cons]
        congr 1
        ring

end TwoThirds
