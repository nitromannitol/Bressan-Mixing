import Mathlib

/-!
# The statements checked by comparator

This file imports only Mathlib. It states, with `sorry` in place of the proofs, the five theorems
that `Solution.lean` proves from the library `Bressan`. The comparator
(https://github.com/leanprover/comparator) checks that every definition used in these statements is
identical in the two files, that the proofs in `Solution.lean` use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`, and that the Lean kernel accepts them. A reader who trusts
Mathlib therefore needs to read only this file to know what is proved.

Everything between this comment and the five statements at the end is a verbatim copy of
`Bressan/Statement.lean`, so that the definitions, and the auxiliary lemmas Lean generates for them,
are identical in the two files.

## The setting

The torus `ℝ² / ℤ²` is represented by `ℤ²`-periodic objects on the plane `Plane = ℝ²`. A flow is a
smooth `ℤ²`-periodic velocity field `velocity t p` together with a smooth trajectory map
`trajectory t p` that commutes with integer translations, starts at the identity, solves the flow
equation for `0 ≤ t ≤ 1`, and has Jacobian determinant one, hence preserves area, for `0 ≤ t ≤ 1`.
Its cost is `∫₀¹ ∫_{[0,1)²} |D_x b(t,p)| dp dt`, with the Frobenius norm of the spatial derivative.
The blue set at time zero is the periodic lower half `halfBand = {p : 0 < frac(p₂) < 1/2}`, and the
blue set at time one is `finalColor X`, its image under the time-one map. A set is mixed at radius
`ε` with fraction `κ` if every Euclidean disk of radius `ε` meets both the set and its complement in
at least `κ` times the area of the disk.

## The statements

* `Bressan.counterexample`: there are flows and radii `ε n ∈ (0, 1/4)` tending to zero such that the
  blue set at time one is mixed at radius `ε n` with fraction `1/(64π)`, while the cost divided by
  `log (1/ε n)` tends to zero.
* `Bressan.no_logarithmic_lower_bound`: there are no `C > 0` and `ε₀ > 0` such that every flow whose
  blue set at time one is mixed at a radius `ε ∈ (0, ε₀)` with fraction `1/(64π)` costs at least
  `C log (1/ε)`. This is the negation of Bressan's Conjecture 1 for area-preserving flows and this
  fraction.
* `Bressan.all_small_radii`: there are `C > 0` and, for every radius `r` with `0 < r < 1/4` and
  `log (1/r) ≥ 4`, a flow of cost at most `C L / log L`, where `L = log (1/r)`, whose blue set is
  mixed at radius `r` with fraction `1/4`, whose blue fraction in every disk of radius `r` differs
  from `1/2` by at most `2 / √L`, and such that the largest such difference tends to zero as `r → 0`.
* `Bressan.Consequences.joint_accuracy`: there is `C > 0` such that, for `ε > 0`, `0 < δ ≤ 1` and
  `M = log (1/(εδ)) ≥ 4`, one flow of cost at most `C M / log M` has blue fraction within `δ` of
  `1/2` in every disk of every radius between `ε` and `1/2`.
* `Bressan.Consequences.superpolynomial_accuracy`: there are flows `X ε` whose cost divided by
  `log (1/ε)` tends to zero as `ε → 0` and such that, for every natural number `m`, once `ε` is small
  the blue fraction of `X ε` is within `ε ^ m` of `1/2` in every disk of every radius between `ε` and
  `1/2`.
-/

/-! Bressan's unit torus is represented by periodic lifts to the Euclidean plane.
At radii below one half, integration on a lifted disk gives its torus area. -/
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace Bressan

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def lattice (k : Fin 2 → ℤ) : Plane := WithLp.toLp 2 (fun i => (k i : ℝ))

def unitCell : Set Plane := {p | ∀ i, p i ∈ Ico 0 1}

def halfBand : Set Plane := {p | Int.fract (p 1) ∈ Ioo 0 (1/2 : ℝ)}

/-- A periodic smooth velocity and an equivariant lift of its area-preserving flow.
Time is extended smoothly beyond the interval on which the equation is required. -/
structure IncompressibleFlow where
  velocity : ℝ → Plane → Plane
  trajectory : ℝ → Plane → Plane
  smoothVelocity : ContDiff ℝ ∞ (Function.uncurry velocity)
  smoothTrajectory : ContDiff ℝ ∞ (Function.uncurry trajectory)
  periodic : ∀ t p k, velocity t (p + lattice k) = velocity t p
  equivariant : ∀ t p k, trajectory t (p + lattice k) = trajectory t p + lattice k
  initial : trajectory 0 = id
  solves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
    HasDerivAt (fun s => trajectory s p) (velocity t (trajectory t p)) t
  jacobian : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
    (fderiv ℝ (trajectory t) p).toLinearMap.det = 1
  preservesArea : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (trajectory t) volume volume

/-- The Frobenius norm of the spatial differential, in the two Euclidean
coordinate directions, as used in the manuscript. -/
def gradientSize (L : Plane →L[ℝ] Plane) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2)

theorem gradientSize_nonneg (L : Plane →L[ℝ] Plane) : 0 ≤ gradientSize L :=
  Real.sqrt_nonneg _

def cost (X : IncompressibleFlow) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)

def mixed (A : Set Plane) (κ ε : ℝ) : Prop :=
  ∀ p : Plane,
    let K := Metric.ball p ε
    κ * volume.real K ≤ volume.real (K ∩ A) ∧ κ * volume.real K ≤ volume.real (K \ A)

def finalColor (X : IncompressibleFlow) : Set Plane := X.trajectory 1 '' halfBand

def fraction : ℝ := 1 / (64 * Real.pi)

/-- The existence assertion from the paper, for the prescribed half-band and fraction. -/
def Counterexample : Prop :=
  ∃ (X : ℕ → IncompressibleFlow) (ε : ℕ → ℝ),
    (∀ n, ε n ∈ Ioo 0 (1/4 : ℝ)) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ n, mixed (finalColor (X n)) fraction (ε n)) ∧
    Tendsto (fun n => cost (X n) / Real.log (1 / ε n)) atTop (𝓝 0)

/-- The conjectured bound restricted to exactly area-preserving flows and one fraction. -/
def LogLowerBound : Prop :=
  ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ (X : IncompressibleFlow) (ε : ℝ),
    ε ∈ Ioo 0 ε₀ → mixed (finalColor X) fraction ε → C * Real.log (1/ε) ≤ cost X

theorem fraction_mem : fraction ∈ Ioo 0 (1/2 : ℝ) := by
  have hp := Real.pi_gt_three
  constructor
  · exact one_div_pos.mpr (by positivity)
  · unfold fraction
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem counterexample_refutes_bound (h : Counterexample) : ¬ LogLowerBound := by
  rintro ⟨C, hC, ε₀, hε₀, bound⟩
  rcases h with ⟨X, ε, hε, hlim, hmixed, hratio⟩
  obtain ⟨n, hn, hr⟩ := ((hlim.eventually_lt_const hε₀).and
    (hratio.eventually_lt_const hC)).exists
  have hpos := (hε n).1
  have hlt := (hε n).2
  have hl : 0 < Real.log (1 / ε n) := Real.log_pos (by
    rw [lt_div_iff₀ hpos]
    linarith)
  exact (not_lt_of_ge (bound (X n) (ε n) ⟨hpos, hn⟩ (hmixed n))) ((div_lt_iff₀ hl).mp hr)

end Bressan

/-! The quantities in the statement of the theorem for all small radii. They are
stated here, rather than with their proofs, so that `Challenge.lean` can copy this
file verbatim. -/
namespace Bressan.Chord

/-- The logarithm of the inverse radius. -/
def logScale (r : ℝ) := Real.log (1/r)

/-- The distance from one half of the blue fraction at time one of the disk of
radius `r` centered at `p`. -/
def deviation (X : IncompressibleFlow) (r : ℝ) (p : Plane) :=
  |volume.real (Metric.ball p r ∩ finalColor X)/(Real.pi*r^2) - 1/2|

def goodRadius (r : ℝ) : Prop := 0 < r ∧ r < 1/4 ∧ 4 ≤ logScale r

/-- For every radius `r` with `goodRadius r`, a flow of cost at most `C L / log L`,
where `L = log (1/r)`, whose blue set at time one is mixed at radius `r` with fraction
`1/4` and whose disks of radius `r` have blue fraction within `2 / √L` of one half; the
largest distance from one half tends to zero as `r → 0`. -/
def AllRadiusBandCorollary : Prop :=
  ∃ C > (0:ℝ), ∃ X : ℝ → IncompressibleFlow,
    (∀ r, goodRadius r → cost (X r) ≤ C*logScale r/Real.log (logScale r) ∧
      mixed (finalColor (X r)) (1/4) r ∧
      ∀ p, deviation (X r) r p ≤ 2/Real.sqrt (logScale r)) ∧
    Tendsto (fun r => ⨆ p, deviation (X r) r p) (𝓝[>] 0) (𝓝 0)

end Bressan.Chord

/-! ## The five statements -/

namespace Bressan

theorem counterexample : Counterexample := sorry

theorem no_logarithmic_lower_bound : ¬ LogLowerBound := sorry

theorem all_small_radii : Chord.AllRadiusBandCorollary := sorry

end Bressan

namespace Bressan.Consequences

open Chord

theorem joint_accuracy :
    ∃ C > (0:ℝ), ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 → 4 ≤ logScale (ε*δ) →
      ∃ X : IncompressibleFlow, cost X ≤ C*logScale (ε*δ)/Real.log (logScale (ε*δ)) ∧
        ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane, deviation X r p ≤ δ := sorry

theorem superpolynomial_accuracy :
    ∃ X : ℝ → IncompressibleFlow,
      Tendsto (fun ε => cost (X ε)/logScale ε) (𝓝[>] 0) (𝓝 0) ∧
      ∀ m : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane,
        deviation (X ε) r p ≤ ε^m := sorry

end Bressan.Consequences
