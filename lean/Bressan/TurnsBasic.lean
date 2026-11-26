import Bressan.Statement

/-! # Moves on the torus: inverses, measure preservation, disks and stripes

Facts about turns, vertical shears and their compositions used in the proofs of the results of the
paper *Mixing by turns and shears*: every move has an inverse move of the same cost, every move
preserves area, a disk of radius at most `1/2` has area `π r²`, and the lower half has area `1/2`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- The inverse of a move: the same half turn, the opposite rotation, or the shear by `-g`. -/
def Move.inv : Move → Move
  | .turn a₁ a₂ s₁ s₂ .half => .turn a₁ a₂ s₁ s₂ .half
  | .turn a₁ a₂ s₁ s₂ .ccw => .turn a₁ a₂ s₁ s₂ .cw
  | .turn a₁ a₂ s₁ s₂ .cw => .turn a₁ a₂ s₁ s₂ .ccw
  | .shear g => .shear (fun x => -g x)

/-- The inverse of a composition: the inverses of its moves in the reverse order. -/
def inverse (ms : List Move) : List Move := (ms.map Move.inv).reverse

/-- The inverse of a valid move is valid. -/
theorem Move.inv_valid {m : Move} (h : m.Valid) : m.inv.Valid := by
  sorry

/-- A move and its inverse have the same turn cost. -/
theorem Move.turnCost_inv (m : Move) : m.inv.turnCost = m.turnCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · cases k <;> rfl
  · rfl

/-- A move and its inverse have the same shear cost. -/
theorem Move.shearCost_inv (m : Move) : m.inv.shearCost = m.shearCost := by
  sorry

/-- The inverse move undoes a valid move. -/
theorem Move.inv_map {m : Move} (h : m.Valid) (z : TwoTorus) : m.inv.map (m.map z) = z := by
  sorry

/-- A valid move undoes its inverse move. -/
theorem Move.map_inv {m : Move} (h : m.Valid) (z : TwoTorus) : m.map (m.inv.map z) = z := by
  sorry

/-- A valid move preserves area. -/
theorem Move.measurePreserving {m : Move} (h : m.Valid) : MeasurePreserving m.map volume volume := by
  sorry

/-- A disk of radius `r ≤ 1/2` on the torus has area `π r²`. -/
theorem volume_disk (c : TwoTorus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    volume (disk c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  sorry

/-- The stripes are measurable. -/
theorem measurableSet_stripes (h : ℝ) : MeasurableSet (stripes h) := by
  sorry

/-- The lower half of the torus has area `1/2`. -/
theorem volume_stripes_one : volume (stripes 1) = 1/2 := by
  sorry

theorem compose_nil (z : TwoTorus) : compose [] z = z := rfl

theorem compose_cons (m : Move) (ms : List Move) (z : TwoTorus) :
    compose (m :: ms) z = compose ms (m.map z) := rfl

theorem compose_append (l₁ l₂ : List Move) (z : TwoTorus) :
    compose (l₁ ++ l₂) z = compose l₂ (compose l₁ z) := by
  simp [compose, List.foldl_append]

theorem inverse_cons (m : Move) (ms : List Move) : inverse (m :: ms) = inverse ms ++ [m.inv] := by
  simp [inverse]

/-- The moves of the inverse of a composition of valid moves are valid. -/
theorem valid_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) : ∀ m ∈ inverse ms, m.Valid := by
  intro m hm
  simp only [inverse, List.mem_reverse, List.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  exact Move.inv_valid (h m' hm')

/-- The inverse composition undoes a composition of valid moves. -/
theorem compose_inverse_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : TwoTorus) :
    compose (inverse ms) (compose ms z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    rw [inverse_cons, compose_append]
    simp only [compose_cons, compose_nil]
    rw [ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]
    exact Move.inv_map (h m List.mem_cons_self) z

/-- A composition of valid moves undoes its inverse composition. -/
theorem compose_compose_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : TwoTorus) :
    compose ms (compose (inverse ms) z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    rw [inverse_cons, compose_append]
    simp only [compose_cons, compose_nil]
    rw [Move.map_inv (h m List.mem_cons_self)]
    exact ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) z

/-- A composition of valid moves preserves area. -/
theorem measurePreserving_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) :
    MeasurePreserving (compose ms) volume volume := by
  induction ms with
  | nil => exact MeasurePreserving.id volume
  | cons m ms ih =>
    have e : compose (m :: ms) = compose ms ∘ m.map := rfl
    rw [e]
    exact (ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))).comp
      (Move.measurePreserving (h m List.mem_cons_self))

/-- The inverse composition has the same turn cost. -/
theorem turnCost_inverse (ms : List Move) : turnCost (inverse ms) = turnCost ms := by
  have e : Move.turnCost ∘ Move.inv = Move.turnCost := funext Move.turnCost_inv
  simp only [turnCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

/-- The inverse composition has the same shear cost. -/
theorem shearCost_inverse (ms : List Move) : shearCost (inverse ms) = shearCost ms := by
  have e : Move.shearCost ∘ Move.inv = Move.shearCost := funext Move.shearCost_inv
  simp only [shearCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

end Bressan.Turns
