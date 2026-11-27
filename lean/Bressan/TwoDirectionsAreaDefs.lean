import Bressan.Statement

/-! ## Variation on closed intervals along a word of shears -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Bressan.TwoDirections

/-- A right-continuous periodic step profile. The base value is the limit from the left at zero.
The cuts in one period have distinct positions, and the signed jumps sum to zero. -/
structure StepProfile where
  base : ℝ
  cuts : Finset ℝ
  jump : ℝ → ℝ
  cuts_mem : ∀ p ∈ cuts, p ∈ Ico 0 1
  sum_jump : ∑ p ∈ cuts, jump p = 0

/-- The value of the profile, including the jump at a cut on its right-hand side. -/
def StepProfile.value (g : StepProfile) (x : ℝ) : ℝ :=
  g.base + ∑ p ∈ g.cuts, if p ≤ Int.fract x then g.jump p else 0

/-- Total variation in one period, including the jump at zero. -/
def StepProfile.variation (g : StepProfile) : ℝ :=
  ∑ p ∈ g.cuts, |g.jump p|

/-- Variation measure of the closed interval from `x-r` to `x+r`. A cut at `p` contributes once
for each integer `n` with `x-r ≤ p+n ≤ x+r`. -/
def StepProfile.bandMass (g : StepProfile) (x r : ℝ) : ℝ :=
  ∑ p ∈ g.cuts, |g.jump p| * (Finset.Icc ⌈x - r - p⌉ ⌊x + r - p⌋).card

/-- A vertical or horizontal shear with a periodic step profile. -/
inductive StepShear
  | vertical (g : StepProfile)
  | horizontal (g : StepProfile)

/-- The torus map of a step shear. -/
def StepShear.map : StepShear → Turns.TwoTorus → Turns.TwoTorus
  | .vertical g, (x, y) => (x, y + (g.value (AddCircle.equivIco 1 0 x) : UnitAddCircle))
  | .horizontal g, (x, y) => (x + (g.value (AddCircle.equivIco 1 0 y) : UnitAddCircle), y)

/-- The sum of the vertical variations in a period. -/
def verticalVariation : List StepShear → ℝ
  | [] => 0
  | .vertical g :: ms => g.variation + verticalVariation ms
  | .horizontal _ :: ms => verticalVariation ms

/-- The sum of the horizontal variations in a period. -/
def horizontalVariation : List StepShear → ℝ
  | [] => 0
  | .vertical _ :: ms => horizontalVariation ms
  | .horizontal g :: ms => g.variation + horizontalVariation ms

/-- The vertical band mass `V_z(d)`, measured at the first coordinate before each vertical shear. -/
def verticalBand : List StepShear → Turns.TwoTorus → ℝ → ℝ
  | [], _, _ => 0
  | .vertical g :: ms, z, d =>
    g.bandMass (AddCircle.equivIco 1 0 z.1) d + verticalBand ms ((StepShear.vertical g).map z) d
  | .horizontal g :: ms, z, d => verticalBand ms ((StepShear.horizontal g).map z) d

/-- The horizontal band mass `H_z(e)`, measured at the second coordinate before each horizontal shear. -/
def horizontalBand : List StepShear → Turns.TwoTorus → ℝ → ℝ
  | [], _, _ => 0
  | .vertical g :: ms, z, e => horizontalBand ms ((StepShear.vertical g).map z) e
  | .horizontal g :: ms, z, e =>
    g.bandMass (AddCircle.equivIco 1 0 z.2) e + horizontalBand ms ((StepShear.horizontal g).map z) e

/-- The set `E_c` of starts with positive radii satisfying both inequalities in (4). -/
def shearWitnessSet (ms : List StepShear) (c : ℝ) : Set Turns.TwoTorus :=
  {z | ∃ d > 0, ∃ e > 0, e ≤ c * verticalBand ms z d ∧ d ≤ c * horizontalBand ms z e}

/-- Lemma 2. The area of `E_c` is bounded by a multiple of the product of the two variations.
At `c = 2` the factor is `2917`. -/
def ShearAreaBound : Prop :=
  ∀ (ms : List StepShear) (c : ℝ), 0 < c →
    let V := verticalVariation ms
    let H := horizontalVariation ms
    let k := 6 * c
    MeasurableSet (shearWitnessSet ms c) ∧
      volume.real (shearWitnessSet ms c) ≤ (37 + 48 * k + 16 * k ^ 2) * V * H ∧
      volume.real (shearWitnessSet ms 2) ≤ 2917 * V * H

end Bressan.TwoDirections
