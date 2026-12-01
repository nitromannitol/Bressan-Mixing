import SuperexponentialChallenge.Torus

-- A verbatim copy of `Superexponential/Appendix.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# Appendix A: the moves are flows of divergence-free fields of bounded variation

This file states Lemma A.1 (`l.turn`) of the paper as `MovesAreFlows`: every shift and every
turn is the time-one map of the regular Lagrangian flow, in the sense of Ambrosio (2004,
Definition 6.1), of a divergence-free vector field `v : 𝕋² → ℝ²` of bounded variation with
`|Dv|(𝕋²)` at most `8` times the cost of the move.

## Fields on the torus

A vector field on the torus is a map `v : TwoTorus → Plane`; its periodic lift to the plane is
`v ∘ project`. An integral over the torus is the integral of the periodic lift over the unit cell
`[0,1)²`, and the smooth functions on the torus are the smooth `ℤ²`-periodic functions on the plane
(`IsPeriodicTest`).

* `DivergenceFree v`: the divergence of `v` vanishes in the sense of distributions,
  `∫_{𝕋²} v · ∇φ = 0` for every smooth function `φ` on the torus.
* `totalVariation v`: the total variation `|Dv|(𝕋²)` of the distributional derivative of `v`, the
  supremum of `∫_{𝕋²} v · div ψ = ∫_{𝕋²} ∑ᵢ vᵢ ∑ⱼ ∂ⱼ ψᵢⱼ` over the smooth matrix fields `ψ` on
  the torus with Frobenius norm `|ψ| ≤ 1` everywhere, with values in `[0, ∞]`. The row `ψ i` of
  `ψ` is a vector field, and `∑ⱼ ∂ⱼ ψᵢⱼ` is its divergence `divergence (ψ i)`. A bounded
  measurable field `v` has bounded variation exactly when `totalVariation v < ∞`.

## Regular Lagrangian flows

Let `b : (0, T) × ℝᵈ → ℝᵈ` be bounded. Ambrosio (2004, Definition 6.1) calls a measurable map
`x ↦ X(·, x)` from a measurable set `A ⊆ ℝᵈ` to `C([0, T]; ℝᵈ)` a *Lagrangian flow* of `b`
starting from `A` if, for almost every `x ∈ A`, `X(t, x) = x + ∫₀ᵗ b(τ, X(τ, x)) dτ` for every
`t ∈ [0, T]` (Definition 5.2). It is *regular* if there are measurable sets `A_h` increasing to
`A` and constants `C_h` with `∫_{A_h} φ(X(t, x)) dx ≤ C_h ∫ |φ(y)| dy` for every `φ ∈ C_c(ℝᵈ)` and
every `t ∈ [0, T]`.

`IsRegularLagrangianFlow v X` is this definition for the autonomous field `b(t, x) = v(x)` on the
plane, with `T = 1` and `A = ℝ²`. Since `C([0, 1]; ℝ²)` is separable, the map `x ↦ X(·, x)` is
measurable when every evaluation `x ↦ X(t, x)` is. For a measurable `X(t, ·)`, the inequality for
every `φ ∈ C_c(ℝ²)` says that the image under `X(t, ·)` of Lebesgue measure on `A_h` is at most
`C_h` times Lebesgue measure; the definition states it in this form. By Ambrosio's uniqueness
theorem (Theorem 6.4), a regular Lagrangian flow of a bounded divergence-free field of locally
bounded variation is unique up to null sets, so `MovesAreFlows` says that each move is *the*
time-one map of the regular Lagrangian flow of its field.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential

/-- A smooth function on the torus, given as a smooth `ℤ²`-periodic function on the plane. -/
def IsPeriodicTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Plane → E) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ p k, φ (p + lattice k) = φ p

/-- The vector field `v` on the torus is divergence-free in the sense of distributions:
`∫_{𝕋²} v · ∇φ = 0` for every smooth function `φ` on the torus. -/
def DivergenceFree (v : TwoTorus → Plane) : Prop :=
  ∀ φ : Plane → ℝ, IsPeriodicTest φ → ∫ p in unitCell, fderiv ℝ φ p (v (project p)) = 0

/-- The total variation `|Dv|(𝕋²)` of the distributional derivative of a vector field `v` on the
torus: the supremum of `∫_{𝕋²} v · div ψ` over the smooth matrix fields `ψ` on the torus with
Frobenius norm at most one, whose rows are the vector fields `ψ i`. -/
def totalVariation (v : TwoTorus → Plane) : ℝ≥0∞ :=
  ⨆ (ψ : Fin 2 → Plane → Plane) (_ : ∀ i, IsPeriodicTest (ψ i))
    (_ : ∀ p, ∑ i, ‖ψ i p‖ ^ 2 ≤ 1),
    ENNReal.ofReal (∫ p in unitCell, ∑ i, v (project p) i * divergence (ψ i) p)

/-- `X` is a regular Lagrangian flow of the autonomous field `v` on `[0, 1]`, starting from the
whole plane, in the sense of Ambrosio (2004, Definition 6.1): every `X(t, ·)` is measurable, every
`X(·, x)` is continuous, almost every trajectory solves `X(t, x) = x + ∫₀ᵗ v(X(τ, x)) dτ` for
`0 ≤ t ≤ 1`, and on measurable sets `A_h` increasing to the plane the images of Lebesgue measure
under `X(t, ·)` are at most constants `C_h` times Lebesgue measure. -/
structure IsRegularLagrangianFlow (v : Plane → Plane) (X : ℝ → Plane → Plane) : Prop where
  measurable : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (X t)
  continuousOn : ∀ x, ContinuousOn (fun t => X t x) (Icc 0 1)
  solves : ∀ᵐ x, ∀ t ∈ Icc (0 : ℝ) 1,
    IntervalIntegrable (fun τ => v (X τ x)) volume 0 t ∧
      X t x = x + ∫ τ in (0 : ℝ)..t, v (X τ x)
  regular : ∃ (A : ℕ → Set Plane) (C : ℕ → ℝ≥0∞), Monotone A ∧ (∀ h, MeasurableSet (A h)) ∧
    (⋃ h, A h) = univ ∧ (∀ h, C h ≠ ⊤) ∧
    ∀ h, ∀ t ∈ Icc (0 : ℝ) 1, (volume.restrict (A h)).map (X t) ≤ C h • volume

/-- Lemma A.1 (`l.turn`): every valid shift and every valid turn is, almost everywhere, the
time-one map of a regular Lagrangian flow of a bounded measurable divergence-free vector field `v`
on the torus with `|Dv|(𝕋²)` at most `8` times the cost of the move. -/
def MovesAreFlows : Prop :=
  ∀ m : Move, m.Valid → ∃ v : TwoTorus → Plane,
    Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ DivergenceFree v ∧
      totalVariation v ≤ ENNReal.ofReal (8 * m.cost) ∧
      ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ x, project (X 1 x) = m.map (project x)

end Superexponential
