import Superexponential.Torus

/-!
# The two steps of the proof of Theorem 1.2

The paper deduces Theorem 1.2 (`Main`) from Proposition 1.3 (`Discrete`) by realizing each move
as a flow and approximating it by a smooth flow, and then by the chord estimate of its last
paragraph. The formal proof replaces the mollification and Ambrosio's stability theorem by a
direct smooth realization of each move up to an exceptional set of small area. This file states
the steps:

* `SmoothRealization`: every finite sequence of valid moves is realized by a smooth incompressible
  flow, up to an exceptional set of area at most `η`, at cost at most a constant times the total
  cost of the moves. The time-one map of the flow descends to a measure-preserving bijection `Φ` of
  the torus, which agrees with the composition of the moves off the exceptional set.
* `ComposeInjective`: the composition of valid moves is injective.
* `ChordEstimate`: if the time-one map of a flow agrees, off a set of area at most `η`, with an
  injective map `F` carrying `A = A_1` to `A_h` up to a null set, with `h = 1/N`, then every ball
  of radius `r ≤ 1` meets the final color in a fraction of its area within
  `h / (2π r) + 8 η / (π r²)` of one half.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

/-- Every finite sequence of valid moves is realized by a smooth incompressible flow, up to an
exceptional set of area at most `η`, at cost at most `C` times its total cost. -/
def SmoothRealization : Prop :=
  ∃ C > (0 : ℝ), ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → ∀ η > (0 : ℝ),
    ∃ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (G : Set TwoTorus),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
      MeasurePreserving Φ volume volume ∧ (∀ p, project (X.trajectory 1 p) = Φ (project p)) ∧
      volume.real G ≤ η ∧ (∀ z ∉ G, Φ z = compose ms z) ∧ cost X ≤ C * totalCost ms

/-- The composition of a sequence of valid moves is injective. -/
def ComposeInjective : Prop :=
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → Function.Injective (compose ms)

/-- The chord estimate: if the time-one map of `X` descends to a measure-preserving bijection `Φ`
of the torus that agrees off a set of area at most `η` with an injective map `F` carrying `A_1` to
`A_{1/N}` up to a null set, then every ball of radius `r ∈ (0, 1]` meets `Φ(1, A)` in a fraction
of its area within `1 / (2π r N) + 8 η / (π r²)` of one half. -/
def ChordEstimate : Prop :=
  ∀ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (F : TwoTorus → TwoTorus)
    (G : Set TwoTorus) (N : ℕ) (r η : ℝ),
    MeasurePreserving Φ volume volume → (∀ p, project (X.trajectory 1 p) = Φ (project p)) →
    volume.real G ≤ η → (∀ z ∉ G, Φ z = F z) → Function.Injective F →
    volume ((F '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0 → 0 < N → 0 < r → r ≤ 1 →
    ∀ p : Plane, deviation X r p ≤ 1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2)

end Superexponential
