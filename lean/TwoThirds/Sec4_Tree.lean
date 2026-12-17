import TwoThirds.Statements

/-!
# Section 4, file 2: the tree of sequences (tex 381, 401)

The sequences `refine_t(𝒮)` that occur in `refine_0(𝒮₀)` form a finite tree (tex 401). A tree is a
move, or a node: a sequence `refine_t(𝒮)` of index `t` on the input `𝒮`, whose body is a list of moves
and children (`Sec4_Tree`). The moves of a tree (`moves`) are the moves of its body in order, with the
moves of each child in its place.

`nodes` lists every node of the tree with its index, its input and the cost of its *own* moves, the
moves of its body outside its children (`Sec4_ownCost`). The cost of the moves of a node is the sum of
the own costs of all nodes below it (`Sec4_Tree.cost_node`), which is how tex 401 counts the cost.

This is a fresh type; it does not use `RStep` or `runR`, and claims nothing about widths.
-/

noncomputable section

namespace TwoThirds

/-- A move, or a sequence `refine_t(𝒮)` with its body of moves and children. -/
inductive Sec4_Tree
  | move (μ : Move)
  | node (t : ℕ) (S : Input) (body : List Sec4_Tree)

mutual
/-- The moves of a tree, in order. -/
def Sec4_Tree.moves : Sec4_Tree → List Move
  | .move μ => [μ]
  | .node _ _ b => Sec4_Tree.movesL b

/-- The moves of a list of trees, in order. -/
def Sec4_Tree.movesL : List Sec4_Tree → List Move
  | [] => []
  | T :: b => T.moves ++ Sec4_Tree.movesL b
end

/-- The cost of the moves of a body outside its children. -/
def Sec4_ownCost : List Sec4_Tree → ℝ
  | [] => 0
  | .move μ :: b => μ.cost + Sec4_ownCost b
  | .node .. :: b => Sec4_ownCost b

/-- The children of a body: its nodes, with their index and input. -/
def Sec4_children : List Sec4_Tree → List (ℕ × Input)
  | [] => []
  | .move _ :: b => Sec4_children b
  | .node t S _ :: b => (t, S) :: Sec4_children b

mutual
/-- Every node of a tree, with its index, its input and the cost of its own moves. -/
def Sec4_Tree.nodes : Sec4_Tree → List (ℕ × Input × ℝ)
  | .move _ => []
  | .node t S b => (t, S, Sec4_ownCost b) :: Sec4_Tree.nodesL b

/-- Every node of a list of trees. -/
def Sec4_Tree.nodesL : List Sec4_Tree → List (ℕ × Input × ℝ)
  | [] => []
  | T :: b => T.nodes ++ Sec4_Tree.nodesL b
end

/-- The sum of the own costs of a list of nodes. -/
def Sec4_costSum (l : List (ℕ × Input × ℝ)) : ℝ := (l.map fun n => n.2.2).sum

theorem Sec4_costSum_append (l l' : List (ℕ × Input × ℝ)) :
    Sec4_costSum (l ++ l') = Sec4_costSum l + Sec4_costSum l' := by
  simp [Sec4_costSum]

theorem Sec4_costSum_cons (n : ℕ × Input × ℝ) (l : List (ℕ × Input × ℝ)) :
    Sec4_costSum (n :: l) = n.2.2 + Sec4_costSum l := by
  simp [Sec4_costSum]

theorem Sec4_ownCost_cons (T : Sec4_Tree) (b : List Sec4_Tree) :
    Sec4_ownCost (T :: b) = Sec4_ownCost [T] + Sec4_ownCost b := by
  cases T <;> simp [Sec4_ownCost]

theorem Sec4_totalCost_append (l l' : List Move) :
    totalCost (l ++ l') = totalCost l + totalCost l' := by
  simp [totalCost]

mutual
/-- The cost of the moves of a tree is the cost of its top move, if it is a move, plus the own costs
of its nodes. -/
theorem Sec4_Tree.cost_eq : ∀ T : Sec4_Tree,
    totalCost T.moves = Sec4_ownCost [T] + Sec4_costSum T.nodes
  | .move μ => by
      simp [Sec4_Tree.moves, Sec4_ownCost, Sec4_Tree.nodes, totalCost, Sec4_costSum]
  | .node t S b => by
      have h := Sec4_Tree.cost_eqL b
      rw [Sec4_Tree.moves, Sec4_Tree.nodes, Sec4_costSum_cons, h]
      simp [Sec4_ownCost]

/-- The same for a list of trees. -/
theorem Sec4_Tree.cost_eqL : ∀ b : List Sec4_Tree,
    totalCost (Sec4_Tree.movesL b) = Sec4_ownCost b + Sec4_costSum (Sec4_Tree.nodesL b)
  | [] => by simp [Sec4_Tree.movesL, Sec4_ownCost, Sec4_Tree.nodesL, totalCost, Sec4_costSum]
  | T :: b => by
      have h1 := Sec4_Tree.cost_eq T
      have h2 := Sec4_Tree.cost_eqL b
      rw [Sec4_Tree.movesL, Sec4_Tree.nodesL, Sec4_totalCost_append, Sec4_costSum_append, h1, h2,
        Sec4_ownCost_cons T b]
      ring
end

/-- **The cost of a sequence is the sum of the own costs of the nodes of its tree** (tex 401). -/
theorem Sec4_Tree.cost_node (t : ℕ) (S : Input) (b : List Sec4_Tree) :
    totalCost (Sec4_Tree.node t S b).moves = Sec4_costSum (Sec4_Tree.node t S b).nodes := by
  rw [Sec4_Tree.cost_eq]
  simp [Sec4_ownCost]

mutual
/-- Every move of a tree is valid. -/
def Sec4_Tree.Valid : Sec4_Tree → Prop
  | .move μ => μ.Valid
  | .node _ _ b => Sec4_Tree.ValidL b

/-- Every move of a list of trees is valid. -/
def Sec4_Tree.ValidL : List Sec4_Tree → Prop
  | [] => True
  | T :: b => T.Valid ∧ Sec4_Tree.ValidL b
end

mutual
theorem Sec4_Tree.valid_moves : ∀ T : Sec4_Tree, T.Valid → ∀ μ ∈ T.moves, μ.Valid
  | .move μ => by
      intro h ν hν
      simp only [Sec4_Tree.moves, List.mem_singleton] at hν
      rw [hν]
      exact h
  | .node t S b => by
      intro h
      rw [Sec4_Tree.moves]
      exact Sec4_Tree.valid_movesL b h

theorem Sec4_Tree.valid_movesL : ∀ b : List Sec4_Tree, Sec4_Tree.ValidL b →
    ∀ μ ∈ Sec4_Tree.movesL b, μ.Valid
  | [] => by
      intro _ μ hμ
      simp [Sec4_Tree.movesL] at hμ
  | T :: b => by
      intro h μ hμ
      rw [Sec4_Tree.movesL, List.mem_append] at hμ
      rcases hμ with hμ | hμ
      · exact Sec4_Tree.valid_moves T h.1 μ hμ
      · exact Sec4_Tree.valid_movesL b h.2 μ hμ
end

end TwoThirds
