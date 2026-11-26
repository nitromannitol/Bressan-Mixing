import Bressan.PlaneODE
import Bressan.SeparationReversal
import Bressan.FlowDivergence

/-! # Localization and dilation of the reversed flow

Section 3, Steps 1, 3 and 4 of the companion paper. A divergence-free periodic field `u` has a stream
function `ψ` with `∇^⊥ψ = u` and `ψ(t,0) = 0`, which need not be periodic. For a smooth compactly
supported cutoff `χ` equal to one on a neighbourhood of the box that contains the relevant
trajectories, the field `∇^⊥(χψ)` agrees with `u` there, has speed at most a constant times that of
`u`, and has cost at most a constant times the cost of `u` on the torus plus its speed. A dilation by
`λ` multiplies the speed by `λ` and the cost by `λ²`. A vertical line cuts an open set into a part of
any prescribed smaller area. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Bressan.Separation
open Bressan.Repair

/-- The localization of a periodic divergence-free field by a cutoff of its stream function. -/
theorem localization : ∃ C₀ > (0:ℝ), ∀ u : ℝ → Plane → Plane,
    ContDiff ℝ ∞ (Function.uncurry u) → (∀ t p k, u t (p + lattice k) = u t p) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (u t) p = 0) →
    ∀ V : ℝ, (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖u t p‖ ≤ V) →
    ∃ w : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry w) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ box 2, w t p = u t p) ∧
      (∀ t p, p ∉ box 4 → w t p = 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (w t) p = 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖w t p‖ ≤ C₀ * V) ∧
      totalVariation 1 w ≤ ENNReal.ofReal
        (C₀ * ((∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (u t) p)) + V)) := by
  sorry

/-- The dilation `D(z) = λ (z - c)` conjugates a flow on the plane to the flow of
`f(t,z) = λ w(t, D⁻¹ z)`. -/
theorem dilation {w Ψ : ℝ → Plane → Plane} (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hΨ : IsFlow w Ψ) {lam : ℝ} (hlam : 0 < lam) (c : Plane) :
    ∃ F : PlaneFlow, (∀ t p, F.velocity t p = lam • w t (lam⁻¹ • p + c)) ∧
      (∀ t p, F.trajectory t p = lam • (Ψ t (lam⁻¹ • p + c) - c)) ∧
      (∀ t p, divergence (F.velocity t) p = divergence (w t) (lam⁻¹ • p + c)) ∧
      totalVariation 1 F.velocity = ENNReal.ofReal (lam ^ 2) * totalVariation 1 w := by
  sorry

/-- The area of the part of a bounded measurable set to the left of a vertical line varies
continuously with the line, so some line cuts off a prescribed smaller area. -/
theorem vertical_cut {S : Set Plane} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {m : ℝ}
    (hm : 0 ≤ m) (hmS : ENNReal.ofReal m ≤ volume S) :
    ∃ x : ℝ, volume (S ∩ {p | p 0 < x}) = ENNReal.ofReal m := by
  sorry

/-- The choice of `n`: a multiple of four, at least eight and at least `N₀`, with
`n^{-n} ≤ ε/128` and `n ≤ C₁ L / log L`, where `L = log (1/ε)`, for every small `ε`. -/
theorem parameters : ∃ C₁ > (0:ℝ), ∀ N₀ : ℝ, ∃ ε₁ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₁, ∃ n : ℕ,
    4 ∣ n ∧ 8 ≤ n ∧ N₀ ≤ n ∧ 1 / ((n^n:ℕ):ℝ) ≤ ε / 128 ∧
      (n:ℝ) ≤ C₁ * Real.log (1/ε) / Real.log (Real.log (1/ε)) := by
  sorry

/-- The odd multiples of `h/2` are spaced by `h`, so one of them lies in `[ε/64, ε/32]`. -/
theorem odd_multiple {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (small : h ≤ ε / 128) :
    ∃ j : ℤ, (2*j+1) * h / 2 ∈ Icc (ε/64) (ε/32) := by
  sorry

/-- The cost on the torus of the time reversal of a flow is its cost. -/
theorem reversed_cost (X : IncompressibleFlow) :
    (∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (reversed X t) p)) = cost X := by
  sorry

/-- The time reversal of a flow with Jacobian one is divergence-free for `0 ≤ t ≤ 1`. -/
theorem reversed_divergence (X : IncompressibleFlow) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (reversed X t) p = 0 := by
  sorry

end Bressan.Separation
