import TwoThirds.Sec4_Groups
import TwoThirds.SlideGroup

/-!
# Patterns at the two ends of the slide and mend phase

After the edge phase a group has full finished columns centered at multiples of `r = ρ_t/2`.
After sliding and mending, the left and right row bands have separate finished half-widths
at the centers of the recut cells, as in (3.6). These are the inputs to reassembly.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The finished column at the `i`th vertical edge before the slide. -/
def Sec4_edgeFinished (k t : ℕ) (D : Segment) (i : ℕ) : Set TwoTorus :=
  let center := D.left + i * (Par.rho k t / 2)
  let d := dHalf (Par.w k t) D.n D.b i
  column (center - d) (center + d)

/-- A cell center after recutting. -/
def Sec4_recutCenter (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  D.left + (j + (1 / 2 : ℝ)) * (Par.rho k t / 2)

/-- The column made of the left-moving and right-moving finished pieces after the slide. -/
def Sec4_splitFinished (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  let l := Sec4_recutCenter k t D j
  let dL := dHalf (Par.w k t) D.n D.b (j + 1)
  let dR := dHalf (Par.w k t) D.n D.b j
  (column (l - dL) (l + dL) ∩ (rowsR (Par.H k t))ᶜ) ∪
    (column (l - dR) (l + dR) ∩ rowsR (Par.H k t))

/-- Retaining the one color orientation shared by all segments of the group. -/
def Sec4_orient (flip : Bool) (X : Set TwoTorus) : Set TwoTorus :=
  if flip then Xᶜ else X

/-- The geometry of the group presented to the edge, slide and reassembly phases. -/
def Sec4_GroupInput (k t : ℕ) (G : Input) : Prop :=
  IsInput k t G ∧ Sec4_Aligned k t G ∧
    (∀ D ∈ G, Odd D.n ∧ ∀ j < D.n, D.b j ≤ Par.rho k t / 1024) ∧
    G.IsChain (fun D D' => D'.left - D.right k t < Par.H k t)

/-- Every gap between two segments of the group is finished. -/
def Sec4_finishedGaps (k J t : ℕ) (G : Input) (X : Set TwoTorus) : Prop :=
  ∀ p ∈ G.zip G.tail, AgreeOn X (Par.F k J) (column (p.1.right k t) p.2.left)

/-- The edge phases have installed the alternating pattern (3.5) with its finished columns. -/
def Sec4_AfterEdges (k J t : ℕ) (G : Input) (flip : Bool) (X : Set TwoTorus) : Prop :=
  Sec4_finishedGaps k J t G X ∧
    ∀ D ∈ G,
      (∀ i ≤ 2 * D.n, AgreeOn X (Par.F k J) (Sec4_edgeFinished k t D i)) ∧
      AgreeOn X (Sec4_orient flip (middle (Par.H k t) (Par.rho k t / 2) D.left))
        (column D.left (D.right k t) \ ⋃ (i : ℕ) (_ : i ≤ 2 * D.n), Sec4_edgeFinished k t D i)

/-- The input to reassembly, after the end strips have been corrected. -/
def Sec4_AfterMends (k J t : ℕ) (G : Input) (flip : Bool) (X : Set TwoTorus) : Prop :=
  Sec4_finishedGaps k J t G X ∧
    ∀ D ∈ G,
      (∀ j < 2 * D.n, AgreeOn X (Par.F k J) (Sec4_splitFinished k t D j)) ∧
      AgreeOn X (Sec4_orient flip (checker (Par.H k t / 2) (Par.rho k t / 2) D.left))
        (column D.left (D.right k t) \ ⋃ (j : ℕ) (_ : j < 2 * D.n), Sec4_splitFinished k t D j)

/-- The sum of the widths of all gaps internal to a group. -/
def Sec4_groupGapWidth (k t : ℕ) (G : Input) : ℝ :=
  ((G.zip G.tail).map fun p => p.2.left - p.1.right k t).sum

end TwoThirds
