import Mathlib

/-! # Two increments of monotone functions on the plane -/
noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bressan.TwoDirections

/-- Partial derivative in the first coordinate. -/
def partialU (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- Partial derivative in the second coordinate. -/
def partialV (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- The Jacobian determinant of the map with coordinates `a` and `b`. -/
def jacobianDensity (a b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU a p * partialV b p - partialV a p * partialU b p

/-- The increment of `f` on the interval of length `r` with left or right endpoint `x`. -/
def oneSidedIncrement (f : ℝ → ℝ) (x r : ℝ) (forward : Bool) : ℝ :=
  if forward then f (x + r) - f x else f x - f (x - r)

/-- The base points admitting the two lengths in (2). Each Boolean selects a forward interval
when true and a backward interval when false. -/
def incrementSet (a b : ℝ × ℝ → ℝ) (k : ℝ) (uForward vForward : Bool) : Set (ℝ × ℝ) :=
  {p | ∃ ℓ > 0, ∃ h > 0,
    h ≤ k * oneSidedIncrement (fun u => a (u, p.2)) p.1 ℓ uForward ∧
    ℓ ≤ k * oneSidedIncrement (fun v => b (p.1, v)) p.2 h vForward}

/-- Lemma 1, with both choices of interval in each coordinate. -/
def IncrementsBound : Prop :=
  ∀ (a b : ℝ × ℝ → ℝ) (C₁ C₂ : ℝ≥0),
    LipschitzWith C₁ a → LipschitzWith C₂ b →
    Bornology.IsBounded (range a) → Bornology.IsBounded (range b) →
    (∀ᵐ p, 0 ≤ partialU a p ∧ 0 ≤ partialV a p ∧ partialU b p ≤ 0 ∧ 0 ≤ partialV b p) →
    Integrable (partialV a) → Integrable (fun p => -partialU b p) →
    Integrable (jacobianDensity a b) →
    ∀ k > 0, ∀ uForward vForward : Bool,
      let T := ∫ p, partialV a p
      let S := ∫ p, -partialU b p
      let J := ∫ p, jacobianDensity a b p
      volume (incrementSet a b k uForward vForward) ≤ ENNReal.ofReal
        (if uForward = vForward then 2 * k * (T + 2 * k * J) + 4 * k * S
         else 2 * k * (S + 2 * k * J) + 4 * k * T)

end Bressan.TwoDirections
