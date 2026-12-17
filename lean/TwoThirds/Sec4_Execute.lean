import TwoThirds.Sec4_TreeCount

/-!
# Executing refinement programs

The tree records the input at each recursive call. The image at which the call starts is
computed in the order of the program, as in `runR`. This lets the recursive argument apply
its hypotheses to the actual child inputs and charge ordinary moves to their parent.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

/-- A body produced by a family of refinements on their respective current images. -/
def Sec4_runTree (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    List RStep → Set TwoTorus → List Sec4_Tree
  | [], _ => []
  | .move μ :: ss, X => .move μ :: Sec4_runTree R ss (μ.map '' X)
  | .call t S :: ss, X =>
    let b := R t S X
    .node t S b :: Sec4_runTree R ss (compose (Sec4_Tree.movesL b) '' X)

theorem Sec4_runTree_moves (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X, Sec4_Tree.movesL (Sec4_runTree R ss X) =
      runR (fun t S Y => Sec4_Tree.movesL (R t S Y)) ss X
  | [], _ => rfl
  | .move μ :: ss, X => by
    simp [Sec4_runTree, Sec4_Tree.movesL, Sec4_Tree.moves, runR, Sec4_runTree_moves R ss]
  | .call t S :: ss, X => by
    simp [Sec4_runTree, Sec4_Tree.movesL, Sec4_Tree.moves, runR, Sec4_runTree_moves R ss]

theorem Sec4_runTree_width (k : ℕ) (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X, Sec4_childWidth k (Sec4_runTree R ss X) = (ss.map (RStep.width k)).sum
  | [], _ => rfl
  | .move μ :: ss, X => by
    simpa [Sec4_runTree, Sec4_childWidth, RStep.width] using Sec4_runTree_width k R ss (μ.map '' X)
  | .call t S :: ss, X => by
    simp only [Sec4_runTree, Sec4_childWidth, List.map_cons, List.sum_cons, RStep.width]
    exact congrArg (activeWidth k t S + ·)
      (Sec4_runTree_width k R ss (compose (Sec4_Tree.movesL (R t S X)) '' X))

/-- The cost contributed by a step at its own index. -/
def Sec4_stepCost : RStep → ℝ
  | .move μ => μ.cost
  | .call _ _ => 0

theorem Sec4_runTree_ownCost (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X, Sec4_ownCost (Sec4_runTree R ss X) = (ss.map Sec4_stepCost).sum
  | [], _ => rfl
  | .move μ :: ss, X => by
    simp only [Sec4_runTree, Sec4_ownCost, List.map_cons, List.sum_cons, Sec4_stepCost]
    exact congrArg (μ.cost + ·) (Sec4_runTree_ownCost R ss (μ.map '' X))
  | .call t S :: ss, X => by
    simpa [Sec4_runTree, Sec4_ownCost, Sec4_stepCost] using
      Sec4_runTree_ownCost R ss (compose (Sec4_Tree.movesL (R t S X)) '' X)

/-- Every child is called on a valid, aligned input and on an image agreeing with that input. -/
def Sec4_callsAgree (k J : ℕ) (R : ℕ → Input → Set TwoTorus → List Move) :
    List RStep → Set TwoTorus → Prop
  | [], _ => True
  | .move μ :: ss, X => Sec4_callsAgree k J R ss (μ.map '' X)
  | .call t S :: ss, X =>
    IsInput k t S ∧ Sec4_Aligned k t S ∧ Agrees k J t S X ∧
      Sec4_callsAgree k J R ss (compose (R t S X) '' X)

theorem Sec4_runTree_children (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X u S b, .node u S b ∈ Sec4_runTree R ss X → RStep.call u S ∈ ss
  | [], _, _, _, _, h => by simp [Sec4_runTree] at h
  | .move μ :: ss, X, u, S, b, h => by
    simp [Sec4_runTree] at h
    exact List.mem_cons_of_mem _ (Sec4_runTree_children R ss (μ.map '' X) u S b h)
  | .call t T :: ss, X, u, S, b, h => by
    rw [Sec4_runTree, List.mem_cons] at h
    rcases h with h | hb
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (Sec4_runTree_children R ss _ u S b hb)

theorem Sec4_runTree_valid (k J : ℕ) (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X,
      (∀ μ, RStep.move μ ∈ ss → μ.Valid) →
      Sec4_callsAgree k J (fun t S Y => Sec4_Tree.movesL (R t S Y)) ss X →
      (∀ t S Y, RStep.call t S ∈ ss → IsInput k t S → Sec4_Aligned k t S →
        Agrees k J t S Y → Sec4_Tree.ValidL (R t S Y)) →
      Sec4_Tree.ValidL (Sec4_runTree R ss X)
  | [], _, _, _, _ => trivial
  | .move μ :: ss, X, hmove, hagree, hR =>
    ⟨hmove μ List.mem_cons_self, Sec4_runTree_valid k J R ss (μ.map '' X)
      (fun ν hν => hmove ν (List.mem_cons_of_mem _ hν)) hagree
      (fun t S Y hS => hR t S Y (List.mem_cons_of_mem _ hS))⟩
  | .call t S :: ss, X, hmove, hagree, hR =>
    ⟨hR t S X List.mem_cons_self hagree.1 hagree.2.1 hagree.2.2.1,
      Sec4_runTree_valid k J R ss _
        (fun μ hμ => hmove μ (List.mem_cons_of_mem _ hμ)) hagree.2.2.2
        (fun u T Y hT => hR u T Y (List.mem_cons_of_mem _ hT))⟩

theorem Sec4_runTree_balance (k J : ℕ) (R : ℕ → Input → Set TwoTorus → List Sec4_Tree) :
    ∀ ss X,
      Sec4_callsAgree k J (fun t S Y => Sec4_Tree.movesL (R t S Y)) ss X →
      (∀ t S Y, RStep.call t S ∈ ss → IsInput k t S → Sec4_Aligned k t S →
        Agrees k J t S Y → (Sec4_Tree.node t S (R t S Y)).WidthBalance k J) →
      Sec4_Tree.WidthBalanceL k J (Sec4_runTree R ss X)
  | [], _, _, _ => trivial
  | .move μ :: ss, X, hagree, hR =>
    ⟨trivial, Sec4_runTree_balance k J R ss (μ.map '' X) hagree
      (fun t S Y hS => hR t S Y (List.mem_cons_of_mem _ hS))⟩
  | .call t S :: ss, X, hagree, hR =>
    ⟨hR t S X List.mem_cons_self hagree.1 hagree.2.1 hagree.2.2.1,
      Sec4_runTree_balance k J R ss _ hagree.2.2.2
        (fun u T Y hT => hR u T Y (List.mem_cons_of_mem _ hT))⟩

end TwoThirds
