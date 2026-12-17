import TwoThirds.Sec4_Width
import TwoThirds.CostArith

/-!
# Counting widths of recursive refinements

A cut of the refinement tree uses at most the original active width. At the leaves it uses
exactly that width. A fixed index is a cut because the indices strictly increase along each
branch. These are the width estimates at the start of Section 4.
-/

noncomputable section

namespace TwoThirds

mutual
/-- The local facts to verify when constructing the body of a refinement. -/
def Sec4_Tree.WidthBalance (k J : ℕ) : Sec4_Tree → Prop
  | .move _ => True
  | .node t S b =>
    IsInput k t S ∧
    (∀ u T c, .node u T c ∈ b → t < u) ∧
    (if t < J then Sec4_childWidth k b = activeWidth k t S else Sec4_children b = []) ∧
    Sec4_Tree.WidthBalanceL k J b

/-- The local facts hold for every refinement in a body. -/
def Sec4_Tree.WidthBalanceL (k J : ℕ) : List Sec4_Tree → Prop
  | [] => True
  | T :: b => T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b
end

/-- The total active width in a list of refinement nodes satisfying a predicate. -/
def Sec4_selectedWidth (k : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (nodes : List (ℕ × Input × ℝ)) : ℝ :=
  (nodes.map fun n => if p n.1 then activeWidth k n.1 n.2.1 else 0).sum

theorem Sec4_selectedWidth_append (k : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (a b : List (ℕ × Input × ℝ)) :
    Sec4_selectedWidth k p (a ++ b) = Sec4_selectedWidth k p a + Sec4_selectedWidth k p b := by
  simp [Sec4_selectedWidth]

theorem Sec4_Tree.nodesL_eq_nil_of_no_children {b : List Sec4_Tree} (hb : Sec4_children b = []) :
    Sec4_Tree.nodesL b = [] := by
  induction b with
  | nil => rfl
  | cons T b ih =>
    cases T with
    | move μ =>
      simpa [Sec4_Tree.nodesL, Sec4_Tree.nodes] using ih (by simpa [Sec4_children] using hb)
    | node t S c => simp [Sec4_children] at hb

mutual
theorem Sec4_Tree.leafWidth (k J : ℕ) : ∀ T : Sec4_Tree, T.WidthBalance k J →
    Sec4_selectedWidth k (J ≤ ·) T.nodes = Sec4_childWidth k [T]
  | .move μ, _ => by simp [Sec4_Tree.nodes, Sec4_childWidth, Sec4_selectedWidth]
  | .node t S b, h => by
    obtain ⟨_, _, hwidth, hb⟩ := h
    by_cases h : t < J
    · have ht : ¬ J ≤ t := by omega
      rw [if_pos h] at hwidth
      have he := Sec4_Tree.leafWidthL k J b hb
      simp only [Sec4_Tree.nodes, Sec4_selectedWidth, List.map_cons, List.sum_cons,
        if_neg ht, zero_add, Sec4_childWidth, List.map_nil, List.sum_nil, add_zero] at ⊢
      exact he.trans hwidth
    · have ht : J ≤ t := by omega
      rw [if_neg h] at hwidth
      simp [Sec4_Tree.nodes, Sec4_selectedWidth, ht, Sec4_childWidth,
        Sec4_Tree.nodesL_eq_nil_of_no_children hwidth]

theorem Sec4_Tree.leafWidthL (k J : ℕ) : ∀ b : List Sec4_Tree, Sec4_Tree.WidthBalanceL k J b →
    Sec4_selectedWidth k (J ≤ ·) (Sec4_Tree.nodesL b) = Sec4_childWidth k b
  | [], _ => by simp [Sec4_Tree.nodesL, Sec4_childWidth, Sec4_selectedWidth]
  | T :: b, h => by
    change T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b at h
    rw [Sec4_Tree.nodesL, Sec4_selectedWidth_append,
      Sec4_Tree.leafWidth k J T h.1, Sec4_Tree.leafWidthL k J b h.2]
    simpa only [List.singleton_append] using (Sec4_childWidth_append k [T] b).symm
end

mutual
theorem Sec4_Tree.selectedWidth_zero_above (k J : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∀ (T : Sec4_Tree) (u : ℕ), T.WidthBalance k J →
      (∀ t S b, T = .node t S b → u < t) → (∀ t, u < t → ¬ p t) →
      Sec4_selectedWidth k p T.nodes = 0
  | .move μ, _, _, _, _ => rfl
  | .node t S b, u, h, htu, hp => by
    obtain ⟨_, hinc, _, hb⟩ := h
    have hut := htu t S b rfl
    have he := Sec4_Tree.selectedWidth_zero_aboveL k J p b u hb
      (fun v R c hc => hut.trans (hinc v R c hc)) hp
    simp only [Sec4_Tree.nodes, Sec4_selectedWidth, List.map_cons, List.sum_cons,
      if_neg (hp t hut), zero_add]
    exact he

theorem Sec4_Tree.selectedWidth_zero_aboveL (k J : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∀ (b : List Sec4_Tree) (u : ℕ), Sec4_Tree.WidthBalanceL k J b →
      (∀ t S c, .node t S c ∈ b → u < t) → (∀ t, u < t → ¬ p t) →
      Sec4_selectedWidth k p (Sec4_Tree.nodesL b) = 0
  | [], _, _, _, _ => rfl
  | T :: b, u, h, hi, hp => by
    change T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b at h
    rw [Sec4_Tree.nodesL, Sec4_selectedWidth_append,
      Sec4_Tree.selectedWidth_zero_above k J p T u h.1
        (fun t S c he => hi t S c (he ▸ List.mem_cons_self)) hp,
      Sec4_Tree.selectedWidth_zero_aboveL k J p b u h.2
        (fun t S c hc => hi t S c (List.mem_cons_of_mem _ hc)) hp, add_zero]
end

mutual
/-- The active widths of all nodes of index `u` sum to at most the active width at the root. -/
theorem Sec4_Tree.levelWidth_le (k J u : ℕ) : ∀ T : Sec4_Tree, T.WidthBalance k J →
    Sec4_selectedWidth k (· = u) T.nodes ≤ Sec4_childWidth k [T]
  | .move μ, _ => by simp [Sec4_Tree.nodes, Sec4_childWidth, Sec4_selectedWidth]
  | .node t S b, h => by
    obtain ⟨hS, hinc, hwidth, hb⟩ := h
    by_cases htu : t = u
    · have he := Sec4_Tree.selectedWidth_zero_aboveL k J (· = u) b t hb hinc
        (fun v hv he => (Nat.ne_of_gt hv) (he.trans htu.symm))
      simp only [Sec4_Tree.nodes, Sec4_childWidth, Sec4_selectedWidth, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_pos htu]
      change activeWidth k t S + Sec4_selectedWidth k (· = u) (Sec4_Tree.nodesL b) ≤
        activeWidth k t S
      rw [he, add_zero]
    · by_cases hJ : t < J
      · rw [if_pos hJ] at hwidth
        have he := Sec4_Tree.levelWidth_leL k J u b hb
        simp only [Sec4_Tree.nodes, Sec4_childWidth, Sec4_selectedWidth, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_neg htu, zero_add]
        exact he.trans_eq hwidth
      · rw [if_neg hJ] at hwidth
        simpa [Sec4_Tree.nodes, Sec4_selectedWidth, htu, Sec4_childWidth,
          Sec4_Tree.nodesL_eq_nil_of_no_children hwidth] using Sec4_activeWidth_nonneg hS

theorem Sec4_Tree.levelWidth_leL (k J u : ℕ) :
    ∀ b : List Sec4_Tree, Sec4_Tree.WidthBalanceL k J b →
      Sec4_selectedWidth k (· = u) (Sec4_Tree.nodesL b) ≤ Sec4_childWidth k b
  | [], _ => by simp [Sec4_Tree.nodesL, Sec4_childWidth, Sec4_selectedWidth]
  | T :: b, h => by
    change T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b at h
    rw [Sec4_Tree.nodesL, Sec4_selectedWidth_append,
      show T :: b = [T] ++ b from rfl, Sec4_childWidth_append]
    exact add_le_add (Sec4_Tree.levelWidth_le k J u T h.1)
      (Sec4_Tree.levelWidth_leL k J u b h.2)
end

end TwoThirds
