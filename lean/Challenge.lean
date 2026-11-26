import Mathlib

/-!
# The statements checked by comparator

This file imports only Mathlib. It states, with `sorry` in place of the proofs, the thirteen theorems
that `Solution.lean` proves from the library `Bressan`. The comparator
(https://github.com/leanprover/comparator) checks that every definition used in these statements is
identical in the two files, that the proofs in `Solution.lean` use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`, and that the Lean kernel accepts them. A reader who trusts
Mathlib therefore needs to read only this file to know what is proved.

Everything between this comment and the statements at the end is a verbatim copy of
`Bressan/Statement.lean`, so that the definitions, and the auxiliary lemmas Lean generates for them,
are identical in the two files.

## The setting

The torus `ℝ² / ℤ²` is represented by the plane `Plane = ℝ²`, with `ℤ²`-periodic velocities and
`ℤ²`-equivariant trajectories. A flow is a smooth `ℤ²`-periodic velocity field `velocity t p`
together with a smooth trajectory map `trajectory t p` that commutes with integer translations,
starts at the identity, solves the flow equation for `0 ≤ t ≤ 1`, and has Jacobian determinant one,
hence preserves area, for `0 ≤ t ≤ 1`. Its cost is `∫₀¹ ∫_{[0,1)²} |D_x b(t,p)| dp dt`, with the
Frobenius norm of the spatial derivative. The blue set at time zero is the periodic lower half
`halfBand = {p : 0 < frac(p₂) < 1/2}`, and the blue set at time one is `finalColor X`, its image
under the time-one map. A set is mixed at radius `ε` with fraction `κ` if every Euclidean disk of
radius `ε` meets both the set and its complement in at least `κ` times the area of the disk. The
area on the torus of a `ℤ²`-periodic set is the area of its part in `[0,1)²`.

For Bressan's Conjecture 2 and the separation theorem, `Space m = ℝ^m` and the total variation of a
velocity field `f` on `[0,T]` is `∫₀ᵀ ∫ |D_x f(t,x)| dx dt` in `[0, ∞]`, with the Frobenius norm. A
flow on the plane, `PlaneFlow`, is a smooth velocity field together with trajectories that start at
the identity and solve the flow equation for `0 ≤ t ≤ 1`.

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
  `M = log (1/(εδ)) ≥ 4`, there is a flow of cost at most `C M / log M` for which every disk of every
  radius between `ε` and `1/2` has blue fraction within `δ` of `1/2`.
* `Bressan.Consequences.superpolynomial_accuracy`: there are flows `X ε` whose cost divided by
  `log (1/ε)` tends to zero as `ε → 0` and such that, for every natural number `m`, once `ε` is small
  every disk of every radius between `ε` and `1/2` has blue fraction of `X ε` within `ε ^ m` of `1/2`.
* `Bressan.band_theorem`: Theorem 1 of *A counterexample to Bressan's mixing conjecture*,
  `BandTheorem`.
* `Bressan.Separation.speed_theorem`: Theorem 2 of *Mixing at bounded speed and separating nearby
  sets in the plane*, `SpeedTheorem`.
* `Bressan.Separation.separation_theorem`: Theorem 1 of the same paper, `SeparationTheorem`.
* `Bressan.Separation.separation_bound_fails`: for every `c > 0` and every `ε₀ > 0` there is
  `ε ∈ (0, ε₀)` at which the inequality of Bressan's Conjecture 2 fails in the plane with `κ' = 1`.
* `Bressan.Separation.separation_bound_fails_dimension`: the same in every dimension `m ≥ 2`.
* `Bressan.Separation.not_conjecture2`: Bressan's Conjecture 2, in the reading `Conjecture2`, is
  false.
* `Bressan.Separation.compact_separation_theorem`: Theorem 1 of *Mixing at bounded speed and
  separating nearby sets in the plane* with `X` compact, `CompactSeparationTheorem`.
* `Bressan.Separation.compact_separation_bound_fails`: for every `m ≥ 2`, every `c > 0` and every
  `ε₀ > 0` there is `ε ∈ (0, ε₀)` at which the inequality of Bressan's Conjecture 2 fails with
  `κ' = 1` for compact sets `X` and `Y`.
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
coordinate directions, as in the papers. -/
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

/-- The existence assertion of the paper on Conjecture 1, for the prescribed half-band and
fraction. -/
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

/-! ## Stripes, divergence and Theorem 1 of the paper on Conjecture 1

For `1/d` a positive integer, the paper on Conjecture 1 writes `A_d = {0 ≤ y mod d < d/2}` and the
paper on Conjecture 2 writes `A_d = {0 < y mod d < d/2}`. Both are lifted to the plane as
`ℤ²`-periodic sets. The area of a `ℤ²`-periodic set on the torus is the area of its part in
`[0,1)²`. -/
namespace Bressan

open scoped symmDiff

/-- The stripes `{0 ≤ y mod d < d/2}` of the paper on Conjecture 1, lifted to the plane. -/
def lowerStripes (d : ℝ) : Set Plane := {p | Int.fract (p 1 / d) < 1/2}

/-- The stripes `{0 < y mod d < d/2}` of the paper on Conjecture 2, lifted to the plane. -/
def stripes (d : ℝ) : Set Plane := {p | Int.fract (p 1 / d) ∈ Ioo 0 (1/2 : ℝ)}

/-- The divergence of a vector field on the plane at a point, the trace of its differential. -/
def divergence (f : Plane → Plane) (p : Plane) : ℝ :=
  LinearMap.trace ℝ Plane (fderiv ℝ f p).toLinearMap

/-- Theorem 1 of the paper on Conjecture 1. There is `C` such that for every multiple of four
`B ≥ 8`, every integer `J ≥ 1` and every `η > 0` some smooth divergence-free flow carries `A_1` to
within area `η` of `A_h`, where `h = B^{-J}`, at cost at most `C (B + J)`. -/
def BandTheorem : Prop :=
  ∃ C > (0:ℝ), ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∀ η > (0:ℝ), ∃ X : IncompressibleFlow,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
    volume.real (((X.trajectory 1 '' lowerStripes 1) ∆ lowerStripes (1 / (B ^ J : ℕ))) ∩ unitCell)
      < η ∧
    cost X ≤ C * (B + J)

end Bressan

/-! ## Bressan's second conjecture and the paper on Conjecture 2

Bressan's Conjecture 2 concerns two sets `X, Y ⊂ ℝ^m` of unit measure and a measure-preserving map
`φ : X → Y` with `|x - φ(x)| ≤ ε`. If the flow `Ψ_t` of a smooth velocity field `f` on
`[0,T] × ℝ^m` satisfies `κ' |Ω| ≤ |Ψ_t(Ω)| ≤ |Ω| / κ'` for every measurable `Ω` and every
`t ∈ [0,T]`, and `|Ψ_T(x) - Ψ_T(y)| ≥ 1` for all `x ∈ X` and `y ∈ Y`, the conjecture asserts
`∫₀ᵀ ∫ |D_x f| ≥ c |log ε|`. Bressan did not state the range of `ε` or what `c` depends on. The
proposition `Conjecture2` takes `c` depending only on `m` and `κ'` and requires the bound for every
`ε ∈ (0,1)`. For `ε ≥ 1 + √m` the bound fails trivially, since two translates of a unit cube at
distance `ε` are already separated by the zero field. The theorem `separation_bound_fails` refutes
the bound for arbitrarily small `ε`, so it also refutes the reading in which the bound is required
only for `ε` below some `ε₀(m, κ')`. -/
namespace Bressan.Separation

open scoped symmDiff ENNReal

/-- Euclidean space `ℝ^m`. -/
abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The Frobenius norm of a linear map of `ℝ^m`. -/
def frobenius {m : ℕ} (L : Space m →L[ℝ] Space m) : ℝ :=
  Real.sqrt (∑ i : Fin m, ‖L (EuclideanSpace.single i (1:ℝ))‖ ^ 2)

/-- The total variation `∫₀ᵀ ∫_{ℝ^m} |D_x f(t,x)| dx dt` of a velocity field, with the Frobenius
norm, as an element of `[0, ∞]`. -/
def totalVariation {m : ℕ} (T : ℝ) (f : ℝ → Space m → Space m) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 T, ∫⁻ x, ENNReal.ofReal (frobenius (fderiv ℝ (f t) x))

/-- The inequality of Bressan's Conjecture 2 in dimension `m` for the compression constant `κ'`,
the constant `c` and the distance `ε`. The flow `Ψ` of `f` is given by its trajectories, which
start at the identity and solve `∂ₜ Ψ_t(x) = f(t, Ψ_t(x))` for `0 ≤ t ≤ T`. -/
def SeparationBound (m : ℕ) (κ' c ε : ℝ) : Prop :=
  ∀ (X Y : Set (Space m)) (φ : Space m → Space m) (T : ℝ) (f Ψ : ℝ → Space m → Space m),
    volume X = 1 → volume Y = 1 → MapsTo φ X Y →
    MeasurePreserving φ (volume.restrict X) (volume.restrict Y) →
    (∀ x ∈ X, ‖x - φ x‖ ≤ ε) → 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ univ) →
    (∀ x, Ψ 0 x = x) →
    (∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Ψ s x) (f t (Ψ t x)) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, ∀ Ω : Set (Space m), MeasurableSet Ω →
      ENNReal.ofReal κ' * volume Ω ≤ volume (Ψ t '' Ω) ∧
        volume (Ψ t '' Ω) ≤ volume Ω / ENNReal.ofReal κ') →
    (∀ x ∈ X, ∀ y ∈ Y, 1 ≤ ‖Ψ T x - Ψ T y‖) →
    ENNReal.ofReal (c * |Real.log ε|) ≤ totalVariation T f

/-- Bressan's Conjecture 2, with `c` depending only on the dimension `m ≥ 2` and on `κ' > 0`, for
every `ε ∈ (0,1)`. -/
def Conjecture2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ κ' : ℝ, 0 < κ' → ∃ c > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) 1, SeparationBound m κ' c ε

/-- A smooth velocity field on the plane together with the trajectories of its flow, which start at
the identity and solve the flow equation for `0 ≤ t ≤ 1`. -/
structure PlaneFlow where
  velocity : ℝ → Plane → Plane
  trajectory : ℝ → Plane → Plane
  smooth : ContDiff ℝ ∞ (Function.uncurry velocity)
  initial : ∀ p, trajectory 0 p = p
  solves : ∀ p, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun s => trajectory s p) (velocity t (trajectory t p)) (Icc 0 1) t

/-- The closed square `[-R, R]²`. -/
def box (R : ℝ) : Set Plane := {p | |p 0| ≤ R ∧ |p 1| ≤ R}

/-- Theorem 1 of the paper on Conjecture 2. There are `C` and a box such that for every
sufficiently small `ε > 0` there are a bounded open set `X` of area one and a smooth
divergence-free velocity field `f`, supported in the box, whose time-one map `P` carries `X` below
the line `y = -1/2` and `Y = X + (0, ε)` above the line `y = 1/2`, with speed at most `C` and total
variation at most `C L / log L`, where `L = log (1/ε)`. -/
def SeparationTheorem : Prop :=
  ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ (X : Set Plane) (F : PlaneFlow),
    IsOpen X ∧ Bornology.IsBounded X ∧ volume X = 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F.velocity t) p = 0) ∧
    (∀ t p, p ∉ box R → F.velocity t p = 0) ∧
    (∀ p ∈ X, F.trajectory 1 p 1 < -1/2) ∧
    (∀ p ∈ X, 1/2 < F.trajectory 1 (p + EuclideanSpace.single 1 ε) 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖F.velocity t p‖ ≤ C) ∧
    totalVariation 1 F.velocity ≤
      ENNReal.ofReal (C * Real.log (1/ε) / Real.log (Real.log (1/ε)))

/-- Theorem 2 of the paper on Conjecture 2. There is `C` such that for every multiple of four
`n ≥ 8` and every `η > 0` some smooth divergence-free flow on the torus carries `A_1` to within area
`η` of `A_{n^{-n}}` at cost at most `C n`, with speed at most `1/4 + C/n` at every time. -/
def SpeedTheorem : Prop :=
  ∃ C > (0:ℝ), ∀ n : ℕ, 4 ∣ n → 8 ≤ n → ∀ η > (0:ℝ), ∃ X : IncompressibleFlow,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
    volume.real (((X.trajectory 1 '' stripes 1) ∆ stripes (1 / (n ^ n : ℕ))) ∩ unitCell) < η ∧
    cost X ≤ C * n ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖X.velocity t p‖ ≤ 1/4 + C/n

end Bressan.Separation

/-! ## Compact sets

The remark at the end of Section 3 of the paper on Conjecture 2 states that the set `X` of
Theorem 1 can be taken compact, and that the products with a cube then give compact sets in every
dimension `m ≥ 2`. -/
namespace Bressan.Separation

open scoped symmDiff ENNReal

/-- The inequality of Bressan's Conjecture 2 for compact sets: `SeparationBound` with the
additional hypotheses that `X` and `Y` are compact. -/
def CompactSeparationBound (m : ℕ) (κ' c ε : ℝ) : Prop :=
  ∀ (X Y : Set (Space m)) (φ : Space m → Space m) (T : ℝ) (f Ψ : ℝ → Space m → Space m),
    IsCompact X → IsCompact Y →
    volume X = 1 → volume Y = 1 → MapsTo φ X Y →
    MeasurePreserving φ (volume.restrict X) (volume.restrict Y) →
    (∀ x ∈ X, ‖x - φ x‖ ≤ ε) → 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ univ) →
    (∀ x, Ψ 0 x = x) →
    (∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Ψ s x) (f t (Ψ t x)) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, ∀ Ω : Set (Space m), MeasurableSet Ω →
      ENNReal.ofReal κ' * volume Ω ≤ volume (Ψ t '' Ω) ∧
        volume (Ψ t '' Ω) ≤ volume Ω / ENNReal.ofReal κ') →
    (∀ x ∈ X, ∀ y ∈ Y, 1 ≤ ‖Ψ T x - Ψ T y‖) →
    ENNReal.ofReal (c * |Real.log ε|) ≤ totalVariation T f

/-- Theorem 1 of the paper on Conjecture 2 with `X` compact. There are `C` and a box such that for
every sufficiently small `ε > 0` there are a compact set `X` of area one and a smooth
divergence-free velocity field `f`, supported in the box, whose time-one map `P` carries `X` below
the line `y = -1/2` and `Y = X + (0, ε)` above the line `y = 1/2`, with speed at most `C` and total
variation at most `C L / log L`, where `L = log (1/ε)`. -/
def CompactSeparationTheorem : Prop :=
  ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ (X : Set Plane) (F : PlaneFlow),
    IsCompact X ∧ volume X = 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F.velocity t) p = 0) ∧
    (∀ t p, p ∉ box R → F.velocity t p = 0) ∧
    (∀ p ∈ X, F.trajectory 1 p 1 < -1/2) ∧
    (∀ p ∈ X, 1/2 < F.trajectory 1 (p + EuclideanSpace.single 1 ε) 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖F.velocity t p‖ ≤ C) ∧
    totalVariation 1 F.velocity ≤
      ENNReal.ofReal (C * Real.log (1/ε) / Real.log (Real.log (1/ε)))

end Bressan.Separation

/-! ## The statements -/

namespace Bressan

theorem counterexample : Counterexample := sorry

theorem no_logarithmic_lower_bound : ¬ LogLowerBound := sorry

theorem all_small_radii : Chord.AllRadiusBandCorollary := sorry

theorem band_theorem : BandTheorem := sorry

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

namespace Bressan.Separation

theorem speed_theorem : SpeedTheorem := sorry

theorem separation_theorem : SeparationTheorem := sorry

theorem separation_bound_fails :
    ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀, ¬ SeparationBound 2 1 c ε := sorry

theorem separation_bound_fails_dimension :
    ∀ m : ℕ, 2 ≤ m → ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀, ¬ SeparationBound m 1 c ε := sorry

theorem not_conjecture2 : ¬ Conjecture2 := sorry

theorem compact_separation_theorem : CompactSeparationTheorem := sorry

theorem compact_separation_bound_fails :
    ∀ m : ℕ, 2 ≤ m → ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀,
      ¬ CompactSeparationBound m 1 c ε := sorry

end Bressan.Separation
