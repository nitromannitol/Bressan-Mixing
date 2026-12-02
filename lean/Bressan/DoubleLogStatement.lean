import Bressan.Statement

/-! # Statements of *A double logarithmic lower bound for the cost of mixing*

This file states Theorem 1 and Corollary 2 of the paper
`proofs/double-logarithmic-lower-bound.tex`. It imports only `Bressan.Statement`, which imports
only Mathlib, and it reads the flows, the cost, the blue set at time one and the mixing condition
exactly as Bressan's Conjecture 1 is read in `Bressan.Statement`:

* a flow is a `Bressan.IncompressibleFlow`: a smooth `ℤ²`-periodic velocity on the plane with
  smooth `ℤ²`-equivariant trajectories that solve the flow equation, have Jacobian one and
  preserve area for `0 ≤ t ≤ 1`;
* `Bressan.cost X` is `∫₀¹ ∫_{[0,1)²} |D_x b(t,x)| dx dt`, with the Frobenius norm;
* `Bressan.finalColor X` is the image at time one of the open lower half
  `{0 < x₂ mod 1 < 1/2}`, which differs from the paper's `A₁ = {0 ≤ x₂ mod 1 < 1/2}` by a set of
  area zero;
* `Bressan.mixed A (1/4) ε` says that every open disk `K` of radius `ε` in the plane satisfies
  `|K|/4 ≤ |K ∩ A|` and `|K|/4 ≤ |K \ A|`, which is the paper's
  `|K|/4 ≤ |K ∩ A| ≤ 3|K|/4`. Disks of radius less than one half project one-to-one onto the
  torus. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Bressan.DoubleLog

/-- Theorem 1 of the paper. If `0 < ε < 1/16` and a smooth area-preserving flow makes the lower
half `1/4`-mixed at scale `ε` at time one, then its cost is at least
`log log (1/ε) / (2.6·10¹⁰) - 1` and at least `10⁻¹⁵ log log (1/ε)`. -/
def DoubleLogBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/16 → ∀ X : IncompressibleFlow, mixed (finalColor X) (1/4) ε →
    Real.log (Real.log (1/ε)) / 2.6e10 - 1 ≤ cost X ∧
      1e-15 * Real.log (Real.log (1/ε)) ≤ cost X

/-- A smooth area-preserving flow on the time interval `[0, τ]`, defined as
`Bressan.IncompressibleFlow` with `τ` in place of `1`: a smooth `ℤ²`-periodic velocity on the
plane and smooth `ℤ²`-equivariant trajectories that start at the identity, solve the flow
equation, have Jacobian one and preserve area for `0 ≤ t ≤ τ`. Time is extended smoothly beyond
the interval on which the equation is required. -/
structure IncompressibleFlowOn (τ : ℝ) where
  velocity : ℝ → Plane → Plane
  trajectory : ℝ → Plane → Plane
  smoothVelocity : ContDiff ℝ ∞ (Function.uncurry velocity)
  smoothTrajectory : ContDiff ℝ ∞ (Function.uncurry trajectory)
  periodic : ∀ t p k, velocity t (p + lattice k) = velocity t p
  equivariant : ∀ t p k, trajectory t (p + lattice k) = trajectory t p + lattice k
  initial : trajectory 0 = id
  solves : ∀ t ∈ Icc (0 : ℝ) τ, ∀ p,
    HasDerivAt (fun s => trajectory s p) (velocity t (trajectory t p)) t
  jacobian : ∀ t ∈ Icc (0 : ℝ) τ, ∀ p,
    (fderiv ℝ (trajectory t) p).toLinearMap.det = 1
  preservesArea : ∀ t ∈ Icc (0 : ℝ) τ, MeasurePreserving (trajectory t) volume volume

/-- Corollary 2 of the paper. Let `τ > 0` and `C ≥ 0`, and let a smooth area-preserving flow on
`[0, τ]` satisfy `‖D_x b(t, ·)‖_{L¹(𝕋²)} ≤ C` for every `t ∈ [0, τ]`. If it makes the lower half
`1/4`-mixed at scale `ε > 0` at time `τ`, then `ε ≥ exp (-exp (2.6·10¹⁰ (C τ + 1)))`. -/
def ScaleBound : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ C : ℝ, 0 ≤ C → ∀ X : IncompressibleFlowOn τ,
    (∀ t ∈ Icc (0 : ℝ) τ, ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p) ≤ C) →
    ∀ ε : ℝ, 0 < ε → mixed (X.trajectory τ '' halfBand) (1/4) ε →
      Real.exp (-Real.exp (2.6e10 * (C * τ + 1))) ≤ ε

end Bressan.DoubleLog
