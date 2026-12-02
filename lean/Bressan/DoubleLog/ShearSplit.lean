import Bressan.DoubleLog.Basic

/-! # Step 4 of the proof of Proposition 8, as a statement

In the frame of the proof of Proposition 8 (centre `0`, coordinates `x = (x 0, x 1)`), Step 4 splits
the first component `V₁` of the field on the square `(-a, a)²`, `a = r/8`, into a shear `g(x₂)`, a
part `V₁ᵇᵈ` that makes `(V₁ᵇᵈ, V₂ᵇᵈ)` divergence-free, and a remainder. This file only states it
(`ShearSplit`). It is proved separately and used in the proof of `LocalDecomposition`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The open square `(-a, a)²`. -/
def openSquare (a : ℝ) : Set Plane := {x | |x 0| < a ∧ |x 1| < a}

/-- The partial derivative `∂ᵢ f`. -/
def pd (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Step 4 of the proof of Proposition 8. Let `V₁, V₂` be smooth with `∂₁V₁ + ∂₂V₂ = 0` on the
square `(-a, a)²`, and `V₂ = V₂ᵇᵈ + Re W` there, where `∂_{z̄} W = h` and `|∂₂∂₂V₂ᵇᵈ| ≤ A₂`. Then
`V₁ = g(x₂) + V₁ᵇᵈ + V₁ᵉʳʳ` on the square, where `∂₁V₁ᵇᵈ + ∂₂V₂ᵇᵈ = 0`, `|∂₂V₁ᵇᵈ| ≤ a A₂`,
`∫ |g'(x₂)| ≤ ∫ |∂₂V₁| + 4a³A₂`, and the remainder `(V₁ᵉʳʳ, Re W)` is bounded in `L¹` by
`3 ∫|W| + 2a ∫|h|` and in `L∞` by `3 sup|W| + 2a sup|h|`. In the paper,
`V₁ᵇᵈ(x) = −∫₀^{x₁} ∂₂V₂ᵇᵈ(s, x₂) ds` and `g(x₂)` is the average over `s ∈ (−a, a)` of
`(V₁ − V₁ᵇᵈ)(s, x₂)`. -/
def ShearSplit : Prop :=
  ∀ (a A₂ BW Bh : ℝ) (V₁ V₂ V₂bd : Plane → ℝ) (W h : Plane → ℂ),
    0 < a → ContDiff ℝ ∞ V₁ → ContDiff ℝ ∞ V₂ → ContDiff ℝ ∞ V₂bd → ContDiff ℝ ∞ W →
    Continuous h →
    (∀ x ∈ openSquare a, pd 0 V₁ x + pd 1 V₂ x = 0) →
    (∀ x ∈ openSquare a, V₂ x = V₂bd x + (W x).re) →
    (∀ x ∈ openSquare a, dbar W x = h x) →
    (∀ x ∈ openSquare a, |pd 1 (pd 1 V₂bd) x| ≤ A₂) →
    (∀ x ∈ openSquare a, ‖W x‖ ≤ BW) → (∀ x ∈ openSquare a, ‖h x‖ ≤ Bh) →
    ∃ (g : ℝ → ℝ) (V₁bd V₁err : Plane → ℝ),
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ V₁bd ∧ ContDiff ℝ ∞ V₁err ∧
      (∀ x ∈ openSquare a, V₁ x = g (x 1) + V₁bd x + V₁err x) ∧
      (∀ x ∈ openSquare a, pd 0 V₁bd x + pd 1 V₂bd x = 0) ∧
      (∀ x ∈ openSquare a, |pd 1 V₁bd x| ≤ a * A₂) ∧
      ∫⁻ x in openSquare a, ENNReal.ofReal |deriv g (x 1)| ≤
        (∫⁻ x in openSquare a, ENNReal.ofReal |pd 1 V₁ x|) + ENNReal.ofReal (4 * a ^ 3 * A₂) ∧
      ∫⁻ x in openSquare a, ENNReal.ofReal (|V₁err x| + |(W x).re|) ≤
        3 * (∫⁻ x in openSquare a, ‖W x‖ₑ) +
          ENNReal.ofReal (2 * a) * ∫⁻ x in openSquare a, ‖h x‖ₑ ∧
      ∀ x ∈ openSquare a, |V₁err x| + |(W x).re| ≤ 3 * BW + 2 * a * Bh

end Bressan.DoubleLog
