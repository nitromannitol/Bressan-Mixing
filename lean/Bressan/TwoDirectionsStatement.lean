import Bressan.Statement

/-! # Mixing by turns and shears in two directions

All areas and distances are those of the unit flat torus. A word lists its moves
in the order in which they act. -/

noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.TwoDirections

/-- A rectangle turn or a vertical shear from the one-direction class, or a horizontal shear. -/
inductive Move
  | ofVertical (m : Turns.Move)
  | horizontal (g : ℝ → ℝ)

/-- Both shear directions use the same periodicity and bounded variation on a closed period. -/
def Move.Valid : Move → Prop
  | .ofVertical m => m.Valid
  | .horizontal g => (Turns.Move.shear g).Valid

/-- Interchanging the coordinates gives the horizontal shear $(x,y) ↦ (x+g(y),y)$. -/
def Move.map : Move → Turns.TwoTorus → Turns.TwoTorus
  | .ofVertical m => m.map
  | .horizontal g => Prod.swap ∘ (Turns.Move.shear g).map ∘ Prod.swap

/-- A turn costs the square of its longer side. -/
def Move.turnCost : Move → ℝ
  | .ofVertical m => m.turnCost
  | .horizontal _ => 0

/-- A shear costs the total variation of its profile on one closed period. -/
def Move.shearCost : Move → ℝ
  | .ofVertical m => m.shearCost
  | .horizontal g => (Turns.Move.shear g).shearCost

/-- The composition of a finite word, starting at the first entry. -/
def compose (ms : List Move) (z : Turns.TwoTorus) : Turns.TwoTorus :=
  ms.foldl (fun p m => m.map p) z

/-- The sum $ρ$ of the turn costs. -/
def turnCost (ms : List Move) : ℝ := (ms.map Move.turnCost).sum

/-- The sum $σ$ of the shear costs in both directions. -/
def shearCost (ms : List Move) : ℝ := (ms.map Move.shearCost).sum

/-- The cost $A = ρ + σ$ of the word. -/
def cost (ms : List Move) : ℝ := turnCost ms + shearCost ms

/-- Proposition 3, inequality (12), for a measure whose two marginals are dominated by area. -/
def PairsBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ μ : Measure (Turns.TwoTorus × Turns.TwoTorus), Turns.MarginalsLe μ →
    ∫ p, max 0 (Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) /
      Turns.truncDist ε p.1 p.2)) ∂μ ≤
      10 * turnCost ms + (μ.real univ + 220 * cost ms) * Real.log (5 + 2 * Real.log (1 / ε))

/-- The lower bound (1) for a measurable set mixed at scale $ε$. -/
def LowerBound : Prop :=
  ∀ κ ε : ℝ, 0 < κ → κ < 1 / 2 → 0 < ε → ε ≤ Real.exp (-16) →
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ E : Set Turns.TwoTorus, MeasurableSet E → Turns.Mixed E κ ε →
    volume.real ((compose ms '' Turns.stripes 1) ∆ E) ≤ κ / 8 →
      κ / 6400 * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤ cost ms

/-- Proposition 2 of *Mixing by turns and shears*, in the class allowing both shear directions. -/
def ConstructionCost : Prop :=
  ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧
    cost ms ≤ 2 * B + 15 * J + 3 ∧
    volume ((compose ms '' Turns.stripes 1) ∆ Turns.stripes (1 / (B ^ J : ℕ))) = 0

/-- For each fixed mixing fraction the upper bound has order $L / \log L$ at every
sufficiently small radius. -/
def Sharpness : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
    ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧ Turns.Mixed (compose ms '' Turns.stripes 1) κ ε ∧
      cost ms ≤ C * Real.log (1 / ε) / Real.log (Real.log (1 / ε))

end Bressan.TwoDirections
