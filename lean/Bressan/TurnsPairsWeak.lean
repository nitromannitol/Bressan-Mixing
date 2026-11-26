import Bressan.TurnsPairsDefs

/-! # Steps 3 and 4 of the proof of Lemma 4 of the paper *Mixing by turns and shears*

Step 3: for every `λ > 0`, the integral over `z` of the number of consecutive elements `a₁ < a₃` of
`{0} ∪ Λ(z) ∪ {N + 1}` with `ω*(a₁, a₃; x(z_{a₁})) > λ` is at most `(1 + 3L) σ / λ`. For a fixed arc
`Γ`, the steps at which the running sum of the variations on `Γ` first exceeds `λ |Γ|` are at most
`ω(0, N + 1; Γ) / (λ |Γ|)` in number, each lies strictly inside every interval with
`ω(a₁, a₃; Γ) > λ |Γ|`, and the points `z` with `x(z_k) ∈ Γ` have area `|Γ|`; summing over the arcs of
`𝒟`, which consists of the circle and fewer than `3L` partitions of it, gives the bound.

Step 4: the number of terms of `Ω(z)` has integral at most `1 + ρ`, and writing
`log (1 + 4y) = ∫₀^y 4 (1 + 4λ)⁻¹ dλ` gives `∫ Ω ≤ (1 + ρ) (1 + log (1 + 4 λ₀))` with
`λ₀ = (1 + 3L) σ / (1 + ρ)`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-- Steps 3 and 4 of the proof of Lemma 4: `Ω` is measurable and integrable, and its integral is at
most `(1 + ρ) (1 + log (1 + 4 (1 + 3L) σ / (1 + ρ)))`. -/
theorem bigOmega_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) :
    Measurable (bigOmega ε ms) ∧ Integrable (bigOmega ε ms) ∧
      ∫ z, bigOmega ε ms z ≤ (1 + turnCost ms) *
        (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms))) := by
  sorry

end Bressan.Turns
