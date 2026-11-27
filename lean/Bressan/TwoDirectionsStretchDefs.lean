import Bressan.TwoDirectionsAreaDefs
import Bressan.TwoDirectionsStatement

/-! # Portions of a trajectory of turns and step shears

The time grid has a power of two slots. Splitting a shear into equal displacements
leaves its map and total variation unchanged. An idle slot fixes every point.
Indices count the slots already executed, so slot $i$ runs from $i$ to $i+1$. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

abbrev Pair := Turns.TwoTorus × Turns.TwoTorus

/-- A turn, a shear with a finite jump list, or an idle time slot. -/
inductive StepMove
  | turn (a₁ a₂ s₁ s₂ : ℝ) (k : Turns.TurnKind)
  | shear (s : StepShear)
  | idle

def StepMove.toMove : StepMove → Move
  | .turn a b u v k => .ofVertical (.turn a b u v k)
  | .shear (.vertical f) => .ofVertical (.shear f.value)
  | .shear (.horizontal f) => .horizontal f.value
  | .idle => .ofVertical (.shear 0)

/-- Only the turns require conditions on their parameters. -/
def StepMove.Valid : StepMove → Prop
  | .turn a b u v k => (Turns.Move.turn a b u v k).Valid
  | _ => True

def StepMove.variation : StepMove → ℝ
  | .shear (.vertical f) | .shear (.horizontal f) => f.variation
  | _ => 0

def totalVariation (w : List StepMove) : ℝ := (w.map StepMove.variation).sum

def totalTurnCost (w : List StepMove) : ℝ := turnCost (w.map StepMove.toMove)

def trajectory (w : List StepMove) (n : ℕ) : Turns.TwoTorus → Turns.TwoTorus :=
  compose ((w.take n).map StepMove.toMove)

def positiveStretch (ε : ℝ) (φ : Turns.TwoTorus → Turns.TwoTorus) (p : Pair) : ℝ :=
  max 0 (Real.log (Turns.truncDist ε (φ p.1) (φ p.2) / Turns.truncDist ε p.1 p.2))

def StepMove.region : StepMove → Set Turns.TwoTorus
  | .turn a b u v _ => Turns.rect a b u v
  | _ => ∅

def hit (w : List StepMove) (p : Pair) (i : ℕ) : Prop :=
  trajectory w i p.1 ∈ (w.getD i .idle).region ∨
    trajectory w i p.2 ∈ (w.getD i .idle).region

/-- The displacement used in a lifted trajectory between hits. -/
def StepMove.displacement : StepMove → Turns.TwoTorus → ℝ × ℝ
  | .shear (.vertical f), z => (0, f.value (AddCircle.equivIco 1 0 z.1 : ℝ))
  | .shear (.horizontal f), z => (f.value (AddCircle.equivIco 1 0 z.2 : ℝ), 0)
  | _, _ => 0

/-- The representative of a circle displacement in $[-1/2,1/2)$. -/
def shortest (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 (-1 / 2) x

/-- The lifted difference at time $b$ begun with a shortest difference at time $a$.
On an interval without a hit, its image in the torus is the actual difference. -/
def liftedDiff (w : List StepMove) (p : Pair) (a b : ℕ) : ℝ × ℝ :=
  let z := trajectory w a p.1
  let z' := trajectory w a p.2
  (shortest (z'.1 - z.1), shortest (z'.2 - z.2)) +
    ∑ i ∈ Finset.Ico a b,
      ((w.getD i .idle).displacement (trajectory w i p.2) -
       (w.getD i .idle).displacement (trajectory w i p.1))

def startRadius (ε : ℝ) (w : List StepMove) (p : Pair) (a : ℕ) : ℝ :=
  Turns.truncDist ε (trajectory w a p.1) (trajectory w a p.2)

/-- By time $b$ both lifted coordinates have reached twice their initial truncated radius.
They may reach this threshold at different indices. -/
def reached (ε : ℝ) (w : List StepMove) (p : Pair) (a b : ℕ) : Prop :=
  let r := startRadius ε w p a
  r < 1/4 ∧ (∃ i ∈ Finset.Icc a b, 2*r ≤ |(liftedDiff w p a i).1|) ∧
    ∃ i ∈ Finset.Icc a b, 2*r ≤ |(liftedDiff w p a i).2|

/-- At a hit or after a completed interval the following slot begins a new portion. -/
def portionStart (ε : ℝ) (w : List StepMove) (p : Pair) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let a := portionStart ε w p i
    if hit w p i ∨ reached ε w p a (i + 1) then i + 1 else a

def completed (ε : ℝ) (w : List StepMove) (p : Pair) (i : ℕ) : Prop :=
  ¬ hit w p i ∧ reached ε w p (portionStart ε w p i) (i + 1)

def completions (ε : ℝ) (w : List StepMove) (p : Pair) : Finset ℕ :=
  (Finset.range w.length).filter (completed ε w p)

def hitCount (w : List StepMove) (p : Pair) : ℝ :=
  ((Finset.range w.length).filter (hit w p)).card

/-- Include the last portion even when it is empty. -/
def portionCount (ε : ℝ) (w : List StepMove) (p : Pair) : ℝ :=
  1 + hitCount w p + (completions ε w p).card

def turnStretch (ε : ℝ) (w : List StepMove) (p : Pair) : ℝ :=
  ∑ i ∈ Finset.range w.length, if hit w p i then
    positiveStretch ε (w.getD i .idle).toMove.map (trajectory w i p.1, trajectory w i p.2) else 0

/-- Endpoints and midpoint in a grid of $2^a$ slots, for a level $j<a$. -/
def cellLeft (a j i : ℕ) := i * 2^(a-j)

def cellRight (a j i : ℕ) := (i+1) * 2^(a-j)

def cellMid (a j i : ℕ) := cellLeft a j i + 2^(a-(j+1))

/-- A completion contained in this cell has the midpoint strictly inside. -/
def charged (ε : ℝ) (w : List StepMove) (a j i : ℕ) : Set Pair :=
  {p | ∃ n ∈ completions ε w p,
    cellLeft a j i ≤ portionStart ε w p n ∧ portionStart ε w p n < cellMid a j i ∧
    cellMid a j i < n+1 ∧ n+1 ≤ cellRight a j i}

def StepMove.shear? : StepMove → Option StepShear
  | .shear s => some s
  | _ => none

/-- The shear subword acting from slot boundary $b$ to slot boundary $c$. -/
def shearSubword (w : List StepMove) (b c : ℕ) : List StepShear :=
  (((w.drop b).take (c-b)).filterMap StepMove.shear?)

def undoShear : StepShear → Turns.TwoTorus → Turns.TwoTorus
  | .vertical f, z => (z.1, z.2 - (f.value (AddCircle.equivIco 1 0 z.1 : ℝ) : UnitAddCircle))
  | .horizontal f, z => (z.1 - (f.value (AddCircle.equivIco 1 0 z.2 : ℝ) : UnitAddCircle), z.2)

/-- The first endpoint at the midpoint, pulled back to the left boundary by the shear subword. -/
def referenceLabel (w : List StepMove) (a j i : ℕ) (z : Turns.TwoTorus) : Turns.TwoTorus :=
  let b := cellLeft a j i
  let q := cellMid a j i
  (shearSubword w b q).reverse.foldl (fun x s => undoShear s x) (trajectory w q z)

def scaleCount (ε : ℝ) : ℕ := 1 + ⌊Real.logb 2 (1/ε)⌋₊

/-- The sum of the centered averages at the dyadic radii from $1$ to $2^{1-D}$. -/
def centeredSum (ε : ℝ) (f : StepProfile) (x : UnitAddCircle) : ℝ :=
  ∑ j ∈ Finset.range (scaleCount ε),
    let r := (2:ℝ)⁻¹^j
    f.bandMass (AddCircle.equivIco 1 0 x : ℝ) r / (2*r)

def StepMove.centeredSum (ε : ℝ) : StepMove → Turns.TwoTorus → ℝ
  | .shear (.vertical f), z => Stretch.centeredSum ε f z.1
  | .shear (.horizontal f), z => Stretch.centeredSum ε f z.2
  | _, _ => 0

def portionSum (ε : ℝ) (w : List StepMove) (z : Turns.TwoTorus) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, (w.getD i .idle).centeredSum ε (trajectory w i z)

end Bressan.TwoDirections.Stretch
