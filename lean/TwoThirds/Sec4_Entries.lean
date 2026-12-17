import TwoThirds.Sec4_TreeCount

/-!
# Counting finish calls

The only entries at a positive index come from finish calls made `Q` indices earlier.
At their parent index these calls charge disjoint portions of the active widths. The
minimum width `e_t` therefore bounds their number, giving (3.11).
-/

noncomputable section

namespace TwoThirds

/-- Calls at index `t + Q` made by this body. -/
def Sec4_finishCalls (k t : ℕ) : List Sec4_Tree → ℕ
  | [] => 0
  | .move _ :: b => Sec4_finishCalls k t b
  | .node u _ _ :: b => (if u = t + Par.Q k then 1 else 0) + Sec4_finishCalls k t b

theorem Sec4_finishCalls_zero {k t : ℕ} {b : List Sec4_Tree} (h : Sec4_children b = []) :
    Sec4_finishCalls k t b = 0 := by
  induction b with
  | nil => rfl
  | cons T b ih =>
    cases T with
    | move μ => exact ih h
    | node u S c => simp [Sec4_children] at h

theorem Sec4_finishCalls_width_le (k t : ℕ) : ∀ b : List Sec4_Tree,
    (∀ u S c, .node u S c ∈ b → IsInput k u S ∧
      (u = t + Par.Q k → Par.e k t ≤ activeWidth k u S)) →
    (Sec4_finishCalls k t b : ℝ) * Par.e k t ≤ Sec4_childWidth k b
  | [], _ => by simp [Sec4_finishCalls, Sec4_childWidth]
  | .move μ :: b, h => by
    simpa [Sec4_finishCalls, Sec4_childWidth] using Sec4_finishCalls_width_le k t b
      (fun u S c hc => h u S c (List.mem_cons_of_mem _ hc))
  | .node u S c :: b, h => by
    have hn := h u S c List.mem_cons_self
    have hb := Sec4_finishCalls_width_le k t b (fun v T d hd => h v T d (List.mem_cons_of_mem _ hd))
    simp only [Sec4_finishCalls, Sec4_childWidth, List.map_cons, List.sum_cons, Nat.cast_add]
    by_cases hu : u = t + Par.Q k
    · simp only [if_pos hu, Nat.cast_one, add_mul, one_mul]
      exact add_le_add (hn.2 hu) hb
    · simp only [if_neg hu, Nat.cast_zero, zero_add]
      exact hb.trans (le_add_of_nonneg_left (Sec4_activeWidth_nonneg hn.1))

mutual
/-- A finish call from any node has the minimum width of its parent's scale. -/
def Sec4_Tree.FinishWidths (k : ℕ) : Sec4_Tree → Prop
  | .move _ => True
  | .node t _ b =>
    (∀ u S c, .node u S c ∈ b → u = t + Par.Q k → Par.e k t ≤ activeWidth k u S) ∧
      Sec4_Tree.FinishWidthsL k b

def Sec4_Tree.FinishWidthsL (k : ℕ) : List Sec4_Tree → Prop
  | [] => True
  | T :: b => T.FinishWidths k ∧ Sec4_Tree.FinishWidthsL k b
end

mutual
/-- The number of finish calls made by all nodes of index `u`. -/
def Sec4_Tree.finishCount (k u : ℕ) : Sec4_Tree → ℕ
  | .move _ => 0
  | .node t _ b => (if t = u then Sec4_finishCalls k t b else 0) + Sec4_Tree.finishCountL k u b

def Sec4_Tree.finishCountL (k u : ℕ) : List Sec4_Tree → ℕ
  | [] => 0
  | T :: b => T.finishCount k u + Sec4_Tree.finishCountL k u b
end

private theorem Sec4_balance_node_mem {k J : ℕ} :
    ∀ {b : List Sec4_Tree}, Sec4_Tree.WidthBalanceL k J b →
      ∀ {u S c}, Sec4_Tree.node u S c ∈ b → IsInput k u S
  | [], _, _, _, _, h => False.elim (List.not_mem_nil h)
  | T :: b, h, u, S, c, hT => by
    change T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b at h
    rcases List.mem_cons.mp hT with he | hT
    · subst T
      exact h.1.1
    · exact Sec4_balance_node_mem h.2 hT

mutual
theorem Sec4_Tree.finishCount_width (k J u : ℕ) :
    ∀ T : Sec4_Tree, T.WidthBalance k J → T.FinishWidths k →
      (T.finishCount k u : ℝ) * Par.e k u ≤ Sec4_selectedWidth k (· = u) T.nodes
  | .move μ, _, _ => by simp [Sec4_Tree.finishCount, Sec4_Tree.nodes, Sec4_selectedWidth]
  | .node t S b, h, hfinish => by
    obtain ⟨hS, _, hbalance, hb⟩ := h
    obtain ⟨hcall, hfinish⟩ := hfinish
    have hrest := Sec4_Tree.finishCount_widthL k J u b hb hfinish
    by_cases htu : t = u
    · subst t
      have hlocal : (Sec4_finishCalls k u b : ℝ) * Par.e k u ≤ activeWidth k u S := by
        by_cases hJ : u < J
        · rw [if_pos hJ] at hbalance
          exact (Sec4_finishCalls_width_le k u b fun v T c hc =>
            ⟨Sec4_balance_node_mem hb hc, hcall v T c hc⟩).trans_eq hbalance
        · rw [if_neg hJ] at hbalance
          rw [Sec4_finishCalls_zero hbalance, Nat.cast_zero, zero_mul]
          exact Sec4_activeWidth_nonneg hS
      simp only [Sec4_Tree.finishCount, Nat.cast_add, add_mul, Sec4_Tree.nodes,
        Sec4_selectedWidth, List.map_cons, List.sum_cons]
      change (Sec4_finishCalls k u b : ℝ) * Par.e k u +
          (Sec4_Tree.finishCountL k u b : ℝ) * Par.e k u ≤
        activeWidth k u S + Sec4_selectedWidth k (· = u) (Sec4_Tree.nodesL b)
      exact add_le_add hlocal hrest
    · simpa only [Sec4_Tree.finishCount, if_neg htu, zero_add, Sec4_Tree.nodes,
        Sec4_selectedWidth, List.map_cons, List.sum_cons] using hrest

theorem Sec4_Tree.finishCount_widthL (k J u : ℕ) :
    ∀ b : List Sec4_Tree, Sec4_Tree.WidthBalanceL k J b → Sec4_Tree.FinishWidthsL k b →
      (Sec4_Tree.finishCountL k u b : ℝ) * Par.e k u ≤
        Sec4_selectedWidth k (· = u) (Sec4_Tree.nodesL b)
  | [], _, _ => by simp [Sec4_Tree.finishCountL, Sec4_Tree.nodesL, Sec4_selectedWidth]
  | T :: b, h, hfinish => by
    change T.WidthBalance k J ∧ Sec4_Tree.WidthBalanceL k J b at h
    change T.FinishWidths k ∧ Sec4_Tree.FinishWidthsL k b at hfinish
    rw [Sec4_Tree.finishCountL, Nat.cast_add, add_mul, Sec4_Tree.nodesL, Sec4_selectedWidth_append]
    exact add_le_add (Sec4_Tree.finishCount_width k J u T h.1 hfinish.1)
      (Sec4_Tree.finishCount_widthL k J u b h.2 hfinish.2)
end

/-- The entries of index `t` are the root at index zero and the finish children at larger
indices. -/
def Sec4_entries (k : ℕ) (T : Sec4_Tree) (t : ℕ) : ℝ :=
  if t = 0 then 1 else if t < Par.Q k then 0 else T.finishCount k (t - Par.Q k)

theorem Sec4_entries_height {k J : ℕ} {b : List Sec4_Tree}
    (h : (Sec4_Tree.node 0 (S0 k) b).WidthBalance k J)
    (hw : (Sec4_Tree.node 0 (S0 k) b).FinishWidths k) :
    ∑ t ∈ Finset.range J, Sec4_entries k (.node 0 (S0 k) b) t * Par.H k t ≤
      1 / Par.m k + J * (1 / Par.K k ^ 12) := by
  apply Cost_entries
  · simp [Sec4_entries]
  · intro t h0 ht
    simp [Sec4_entries, h0.ne', ht]
  · intro u
    have hQ : 0 < Par.Q k := by simp [Sec4_Q_eq]
    have h0 : u + Par.Q k ≠ 0 := by omega
    simp only [Sec4_entries, if_neg h0, if_neg (show ¬ u + Par.Q k < Par.Q k by omega),
      Nat.add_sub_cancel]
    have he := (Sec4_Tree.finishCount_width k J u _ h hw).trans
      (Sec4_Tree.levelWidth_le k J u _ h)
    simpa [Sec4_childWidth, Sec4_S0_width] using he

end TwoThirds
