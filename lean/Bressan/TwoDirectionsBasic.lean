import Bressan.TwoDirectionsStatement
import Bressan.TurnsBasic

/-! # Inverses and area for words with both shear directions -/

noncomputable section
open MeasureTheory
namespace Bressan.TwoDirections

/-- Reverse a single operation. -/
def Move.inv : Move → Move
  | .ofVertical m => .ofVertical m.inv
  | .horizontal g => .horizontal (fun y => -g y)

/-- Apply the inverse operations in reverse order. -/
def inverse (ms : List Move) : List Move := (ms.map Move.inv).reverse

theorem Move.inv_valid {m : Move} (hm : m.Valid) : m.inv.Valid := by
  cases m with
  | ofVertical m => exact Turns.Move.inv_valid hm
  | horizontal g => exact Turns.Move.inv_valid (m := .shear g) hm

theorem Move.inv_map {m : Move} (hm : m.Valid) (z : Turns.TwoTorus) :
    m.inv.map (m.map z) = z := by
  cases m with
  | ofVertical m => exact Turns.Move.inv_map hm z
  | horizontal g =>
    exact congrArg Prod.swap (Turns.Move.inv_map (m := .shear g) hm z.swap)

theorem Move.map_inv {m : Move} (hm : m.Valid) (z : Turns.TwoTorus) :
    m.map (m.inv.map z) = z := by
  cases m with
  | ofVertical m => exact Turns.Move.map_inv hm z
  | horizontal g => exact congrArg Prod.swap (Turns.Move.map_inv (m := .shear g) hm z.swap)

theorem Move.measurePreserving {m : Move} (hm : m.Valid) :
    MeasurePreserving m.map volume volume := by
  cases m with
  | ofVertical m => exact Turns.Move.measurePreserving hm
  | horizontal g =>
    have hswap : MeasurePreserving Prod.swap (volume : Measure Turns.TwoTorus) volume :=
      Measure.measurePreserving_swap
    exact hswap.comp ((Turns.Move.measurePreserving (m := .shear g) hm).comp hswap)

theorem compose_nil (z : Turns.TwoTorus) : compose [] z = z := rfl

theorem compose_cons (m : Move) (ms : List Move) (z : Turns.TwoTorus) :
    compose (m :: ms) z = compose ms (m.map z) := rfl

theorem compose_append (l₁ l₂ : List Move) (z : Turns.TwoTorus) :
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
theorem compose_inverse_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : Turns.TwoTorus) :
    compose (inverse ms) (compose ms z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    rw [inverse_cons, compose_append]
    simp only [compose_cons, compose_nil]
    rw [ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]
    exact Move.inv_map (h m List.mem_cons_self) z

/-- A composition of valid moves undoes its inverse composition. -/
theorem compose_compose_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : Turns.TwoTorus) :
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

theorem Move.turnCost_inv (m : Move) : m.inv.turnCost = m.turnCost := by
  cases m with
  | ofVertical m => exact m.turnCost_inv
  | horizontal _ => rfl

theorem Move.shearCost_inv (m : Move) : m.inv.shearCost = m.shearCost := by
  cases m with
  | ofVertical m => exact m.shearCost_inv
  | horizontal g => exact (Turns.Move.shear g).shearCost_inv

theorem turnCost_inverse (ms : List Move) : turnCost (inverse ms) = turnCost ms := by
  have e : Move.turnCost ∘ Move.inv = Move.turnCost := funext Move.turnCost_inv
  simp only [turnCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

/-- The inverse composition has the same shear cost. -/
theorem shearCost_inverse (ms : List Move) : shearCost (inverse ms) = shearCost ms := by
  have e : Move.shearCost ∘ Move.inv = Move.shearCost := funext Move.shearCost_inv
  simp only [shearCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

theorem cost_inverse (ms : List Move) : cost (inverse ms) = cost ms := by
  rw [cost, turnCost_inverse, shearCost_inverse, cost]

theorem turnCost_nonneg (ms : List Move) : 0 ≤ turnCost ms := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  rcases m with ((⟨a, b, s, t, k⟩ | g) | g)
  · exact sq_nonneg _
  · exact le_rfl
  · exact le_rfl

theorem shearCost_nonneg (ms : List Move) : 0 ≤ shearCost ms := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  rcases m with ((⟨a, b, s, t, k⟩ | g) | g)
  · exact le_rfl
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_nonneg

end Bressan.TwoDirections
