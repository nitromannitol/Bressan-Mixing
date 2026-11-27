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

theorem Move.inv_valid {m : Move} (hm : m.Valid) : m.inv.Valid := by sorry

theorem Move.inv_map {m : Move} (hm : m.Valid) (z : Turns.TwoTorus) :
    m.inv.map (m.map z) = z := by sorry

theorem Move.map_inv {m : Move} (hm : m.Valid) (z : Turns.TwoTorus) :
    m.map (m.inv.map z) = z := by sorry

theorem Move.measurePreserving {m : Move} (hm : m.Valid) :
    MeasurePreserving m.map volume volume := by sorry

theorem valid_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) :
    ∀ m ∈ inverse ms, m.Valid := by sorry

theorem compose_inverse_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : Turns.TwoTorus) :
    compose (inverse ms) (compose ms z) = z := by sorry

theorem compose_compose_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : Turns.TwoTorus) :
    compose ms (compose (inverse ms) z) = z := by sorry

theorem measurePreserving_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) :
    MeasurePreserving (compose ms) volume volume := by sorry

theorem turnCost_inverse (ms : List Move) : turnCost (inverse ms) = turnCost ms := by sorry

theorem cost_inverse (ms : List Move) : cost (inverse ms) = cost ms := by sorry

theorem turnCost_nonneg (ms : List Move) : 0 ≤ turnCost ms := by sorry

theorem shearCost_nonneg (ms : List Move) : 0 ≤ shearCost ms := by sorry

end Bressan.TwoDirections
