import TwoThirds.Sec4_GatherGeometry
import TwoThirds.Sec4_GroupBudget

/-! ## The last two reserve exchanges in each recut cell -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus column)

def PlaceCell (k J t : ℕ) (D : Segment) (j : ℕ) (flip : Bool) (X : Set TwoTorus) : Prop :=
  let l := Sec4_recutCenter k t D j
  let d := dHalf (Par.w k t) D.n D.b (j + 1)
  let a := Sec4_reserveLeft k t D j
  let b := Sec4_reserveRight k t D j
  let g := Par.g k t
  let cell := column (Sec4_recutLeft k t D j) (Sec4_recutLeft k t D (j+1))
  let P := Sec4_orient flip (checker (Par.H k t / 2) (Par.rho k t / 2) D.left)
  AgreeOn X (Par.F k J) (column (l-d) (l+d)) ∧
    AgreeOn X (Par.F k J) (column a (a+g)) ∧
    AgreeOn X (Par.F k J) (column b (b+g)) ∧
    AgreeOn X P (cell \ (column (l-d) (l+d) ∪ column a (a+g) ∪ column b (b+g)))

def PlaceReady (k J t : ℕ) (G : Input) (flip : Bool) (X : Set TwoTorus) : Prop :=
  Sec4_finishedGaps k J t G X ∧ ∀ D ∈ G, ∀ j < 2 * D.n, PlaceCell k J t D j flip X

end TwoThirds
