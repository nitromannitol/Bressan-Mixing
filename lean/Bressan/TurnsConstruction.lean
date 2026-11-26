import Bressan.TurnsBasic

/-! # Proposition 2 of the paper *Mixing by turns and shears*

The construction of Theorem 1 of the paper on Conjecture 1 is a composition of turns and vertical
shears, up to a set of measure zero: the shears `S_t` cost `2B` in total, the quarter turns of the
squares cost `1` at each width, the half turns that perform the exchanges of strips cost less than
`14` at each width, and the translations of the last two columns cost less than `3` in total. Its
inverse carries the lower half `A_1` onto the stripes `A_h`, `h = B^{-J}`, up to a set of measure
zero. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- Proposition 2 of the paper *Mixing by turns and shears*. -/
theorem construction_cost : ConstructionCost := by
  sorry

end Bressan.Turns
