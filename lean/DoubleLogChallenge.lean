import DoubleLogChallenge.Statement

/-!
# The statements of *A double logarithmic lower bound for the cost of mixing* checked by comparator

This file and `DoubleLogChallenge/Statement.lean` depend only on Mathlib. They state, with `sorry`
in place of the proofs, Theorem 1 and Corollary 2 of the paper
`proofs/double-logarithmic-lower-bound.tex`, the two theorems listed in
`comparator-double-log.json`. The comparator (https://github.com/leanprover/comparator) checks that
every definition used in these statements is identical here and in the library `Bressan`, that the
proofs in `DoubleLogSolution.lean` use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`, and that the Lean kernel accepts them.

`DoubleLogChallenge/Statement.lean` copies `Bressan/Statement.lean` (the torus, flows, cost and
mixing, as in Bressan's Conjecture 1), and the definitions below copy
`Bressan/DoubleLogStatement.lean`, both verbatim. They are in two files as in the library because
Lean shares the auxiliary lemmas it generates for a definition (for instance for the numeral
`16 : ℝ`) with the earlier definitions of the same file, so the copies are identical to the
originals only file by file.

* `Bressan.DoubleLog.doubleLogBound`: Theorem 1, `DoubleLogBound`. If `0 < ε < 1/16` and a flow
  makes the blue set at time one mixed at radius `ε` with fraction `1/4`, then its cost is at least
  `log log (1/ε) / (2.6·10¹⁰) − 1` and at least `10⁻¹⁵ log log (1/ε)`.
* `Bressan.DoubleLog.scaleBound`: Corollary 2, `ScaleBound`. A flow on `[0, τ]` with
  `‖D_x b(t)‖_{L¹} ≤ C` for every `t` is mixed at no radius below
  `exp (−exp (2.6·10¹⁰ (C τ + 1)))`.
-/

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

/-! ## The statements -/

theorem doubleLogBound : DoubleLogBound := sorry

theorem scaleBound : ScaleBound := sorry

end Bressan.DoubleLog
