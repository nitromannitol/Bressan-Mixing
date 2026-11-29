import Mathlib

/-!
# The statements checked by comparator

This file imports only Mathlib. It states, with `sorry` in place of the proofs, the theorems
listed in `comparator.json`. The comparator
(https://github.com/leanprover/comparator) checks that every definition used in these statements is
identical in the two files, that the proofs in `Solution.lean` use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`, and that the Lean kernel accepts them. A reader who trusts
Mathlib therefore needs to read only this file to know what is proved.

The definitions below are copied verbatim from `Bressan/Statement.lean`. This also fixes the names
of the auxiliary lemmas that Lean generates for their definitions.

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

For the paper *Mixing by turns and shears*, the torus is `TwoTorus = UnitAddCircle × UnitAddCircle`
with its Haar measure of total mass one and the Euclidean distance `tdist`. A `Move` is a turn of the
image of an open axis-parallel rectangle (a half turn, or a rotation by `±π/2` of a square) or a
vertical shear `(x, y) ↦ (x, y + g(x))`; a turn costs the square of its longer side, and a shear the
total variation of `g` over a period. A composition is a list of moves, applied from the first.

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
* `Bressan.Turns.lower_bound`: Theorem 1 of *Mixing by turns and shears*, `LowerBound`: the lower
  bound for compositions of turns and vertical shears that carry `A_1` close to a mixed set.
* `Bressan.Turns.construction_cost`: Proposition 2 of the same paper, `ConstructionCost`: the
  construction of *A counterexample to Bressan's mixing conjecture* is a composition of turns and
  vertical shears of cost at most `2B + 15J + 3`.
* `Bressan.Turns.stripes_lower_bound`: Corollary 3 of the same paper, `StripesLowerBound`.
* `Bressan.Turns.pairs_bound`: Lemma 4 of the same paper, `PairsBound`.

* In `Bressan.TwoDirections`, `lower_bound` gives Theorem 1 of *Mixing by turns and shears
  in two directions*. The declarations `construction_cost` and `sharpness` give the construction
  cost used after Theorem 1 and the matching order for each fixed mixing fraction.
* `pairs_bound` proves Proposition 2 with the positive part of the logarithm. The declaration
  `pairs_bound_coarse` gives a further bound using that the measure of pairs has mass at most one.
* `shear_area_bound` gives Lemma 3 and the value of its constant at two. The declaration
  `increments_bound` gives the orientation-dependent estimate proved in Section 4.1 for Lemma 4.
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

/-! ## Mixing by turns and shears

The paper *Mixing by turns and shears* studies compositions of turns of rectangles and vertical
shears on the torus `𝕋² = (ℝ/ℤ)²`, represented here by `UnitAddCircle × UnitAddCircle` with its
Haar measure of total mass one. The distance on the torus is the Euclidean one,
`d(z, w) = √(d(x, x')² + d(y, y')²)`, where `d` on `ℝ/ℤ` is the distance to the nearest integer of
the difference. -/
namespace Bressan.Turns

open scoped symmDiff ENNReal

/-- The torus `(ℝ/ℤ)²`. -/
abbrev TwoTorus := UnitAddCircle × UnitAddCircle

/-- The Euclidean distance `d` on the torus. -/
def tdist (z w : TwoTorus) : ℝ := Real.sqrt (dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2)

/-- The distance truncated at `ε`, `d_ε(z, w) = max (d(z, w), ε)`. -/
def truncDist (ε : ℝ) (z w : TwoTorus) : ℝ := max (tdist z w) ε

/-- The open disk of radius `r` about `c`. -/
def disk (c : TwoTorus) (r : ℝ) : Set TwoTorus := {w | tdist w c < r}

/-- The horizontal stripes `A_h = {0 ≤ y mod h < h/2}` of period `h`, for `1/h` a positive integer;
the height `y` is taken in `[0, 1)`. In particular `stripes 1` is the lower half `A_1`. -/
def stripes (h : ℝ) : Set TwoTorus :=
  {z | Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) < 1/2}

/-- A set `E` is `κ`-mixed at scale `ε` if every disk `K` of radius `ε` satisfies
`κ |K| ≤ |K ∩ E| ≤ (1 - κ) |K|`. -/
def Mixed (E : Set TwoTorus) (κ ε : ℝ) : Prop :=
  ∀ c : TwoTorus, κ * volume.real (disk c ε) ≤ volume.real (disk c ε ∩ E) ∧
    volume.real (disk c ε ∩ E) ≤ (1 - κ) * volume.real (disk c ε)

/-- The image in the torus of the open rectangle `(a₁, a₁ + s₁) × (a₂, a₂ + s₂)` of the plane. -/
def rect (a₁ a₂ s₁ s₂ : ℝ) : Set TwoTorus :=
  (fun p : ℝ × ℝ => ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) ''
    (Ioo a₁ (a₁ + s₁) ×ˢ Ioo a₂ (a₂ + s₂))

/-- The three kinds of turn: the half turn and the rotations by `π/2` and by `-π/2`. -/
inductive TurnKind
  | half
  | ccw
  | cw

/-- The rotation of kind `k` about the point `p`: `z ↦ 2p - z`, or `z ↦ p + R(z - p)` with
`R(u, v) = (-v, u)` for `ccw` and `R(u, v) = (v, -u)` for `cw`. -/
def TurnKind.rotate (k : TurnKind) (p z : TwoTorus) : TwoTorus :=
  match k with
  | .half => (p.1 + p.1 - z.1, p.2 + p.2 - z.2)
  | .ccw => (p.1 - (z.2 - p.2), p.2 + (z.1 - p.1))
  | .cw => (p.1 + (z.2 - p.2), p.2 - (z.1 - p.1))

/-- A turn of the rectangle `rect a₁ a₂ s₁ s₂`, or the vertical shear `(x, y) ↦ (x, y + g(x))`. -/
inductive Move
  | turn (a₁ a₂ s₁ s₂ : ℝ) (kind : TurnKind)
  | shear (g : ℝ → ℝ)

/-- The conditions of the paper: the sides of a turned rectangle lie in `(0, 1]`, and a rotation by
`±π/2` turns a square; the function of a vertical shear is `1`-periodic and of bounded variation. -/
def Move.Valid : Move → Prop
  | .turn _ _ s₁ s₂ k => s₁ ∈ Ioc (0:ℝ) 1 ∧ s₂ ∈ Ioc (0:ℝ) 1 ∧ (k = .half ∨ s₁ = s₂)
  | .shear g => Function.Periodic g 1 ∧ BoundedVariationOn g (Icc 0 1)

open scoped Classical in
/-- The map of a move. A turn rotates the points of its rectangle about the center
`(a₁ + s₁/2, a₂ + s₂/2)` and fixes every other point; a vertical shear maps `(x, y)` to
`(x, y + g(x))`. -/
def Move.map : Move → TwoTorus → TwoTorus
  | .turn a₁ a₂ s₁ s₂ k => fun z =>
      if z ∈ rect a₁ a₂ s₁ s₂ then
        k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)) z
      else z
  | .shear g => fun z => (z.1, z.2 + ((g (AddCircle.equivIco 1 0 z.1 : ℝ) : ℝ) : UnitAddCircle))

/-- The cost of a move if it is a turn: the square of the longer side; zero for a shear. -/
def Move.turnCost : Move → ℝ
  | .turn _ _ s₁ s₂ _ => max s₁ s₂ ^ 2
  | .shear _ => 0

/-- The cost of a move if it is a vertical shear: the total variation of `g` over a period; zero
for a turn. -/
def Move.shearCost : Move → ℝ
  | .turn _ _ _ _ _ => 0
  | .shear g => (eVariationOn g (Icc 0 1)).toReal

/-- The composition `φ_N ∘ ⋯ ∘ φ_1` of the list `[φ_1, …, φ_N]`. -/
def compose (ms : List Move) (z : TwoTorus) : TwoTorus :=
  ms.foldl (fun z m => m.map z) z

/-- The total cost `ρ` of the turns of a composition. -/
def turnCost (ms : List Move) : ℝ := (ms.map Move.turnCost).sum

/-- The total cost `σ` of the vertical shears of a composition. -/
def shearCost (ms : List Move) : ℝ := (ms.map Move.shearCost).sum

/-- A measure on `𝕋² × 𝕋²` has marginals at most Lebesgue measure. -/
def MarginalsLe (μ : Measure (TwoTorus × TwoTorus)) : Prop :=
  ∀ F : Set TwoTorus, MeasurableSet F → μ (F ×ˢ univ) ≤ volume F ∧ μ (univ ×ˢ F) ≤ volume F

/-- Theorem 1 of the paper *Mixing by turns and shears*. -/
def LowerBound : Prop :=
  ∀ κ η ε : ℝ, 0 < κ → κ < 1/2 → 0 ≤ η → η ≤ κ/8 → 0 < ε → ε < κ/16 →
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ E : Set TwoTorus, MeasurableSet E → Mixed E κ ε →
  volume.real ((compose ms '' stripes 1) ∆ E) ≤ η →
    κ/8 * Real.log (κ/(16*ε)) ≤ 10 * turnCost ms + 2 * (1 + turnCost ms) *
      (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms))) ∧
    (ε < (κ/16)^2 → κ * Real.log (1/ε) / (32 * (6 + Real.log (1 + 32 * Real.log (1/ε)))) - 1 ≤
      turnCost ms + shearCost ms)

/-- Proposition 2 of the paper *Mixing by turns and shears*: the cost of the construction. -/
def ConstructionCost : Prop :=
  ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧
    turnCost ms + shearCost ms ≤ 2 * B + 15 * J + 3 ∧
    volume ((compose ms '' stripes 1) ∆ stripes (1 / (B ^ J : ℕ))) = 0

/-- Corollary 3 of the paper *Mixing by turns and shears*: the lower bound for the stripes. -/
def StripesLowerBound : Prop :=
  ∀ h : ℝ, 0 < h → h < 1/8192 → (∃ n : ℕ, h = 1 / n) →
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  volume.real ((compose ms '' stripes 1) ∆ stripes h) ≤ 1/32 →
    Real.log (1/(2*h)) / (128 * (6 + Real.log (1 + 32 * Real.log (1/(2*h))))) - 1 ≤
      turnCost ms + shearCost ms

/-- Lemma 4 of the paper *Mixing by turns and shears*. -/
def PairsBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ μ : Measure (TwoTorus × TwoTorus), MarginalsLe μ →
    ∫ p, Real.log (truncDist ε (compose ms p.1) (compose ms p.2) / truncDist ε p.1 p.2) ∂μ ≤
      10 * turnCost ms + 2 * (1 + turnCost ms) *
        (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms)))

end Bressan.Turns

/-! # Mixing by turns and shears in two directions

All areas and distances are those of the unit flat torus. A word lists its moves
in the order in which they act. -/

noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.TwoDirections

/-- A rectangle turn or a vertical shear from the one-direction class, or a horizontal shear. -/
inductive Move
  | ofVertical (m : Turns.Move)
  | horizontal (g : ℝ → ℝ)

/-- Both shear directions use the same periodicity and bounded variation on a closed period. -/
def Move.Valid : Move → Prop
  | .ofVertical m => m.Valid
  | .horizontal g => (Turns.Move.shear g).Valid

/-- Interchanging the coordinates gives the horizontal shear $(x,y) ↦ (x+g(y),y)$. -/
def Move.map : Move → Turns.TwoTorus → Turns.TwoTorus
  | .ofVertical m => m.map
  | .horizontal g => Prod.swap ∘ (Turns.Move.shear g).map ∘ Prod.swap

/-- A turn costs the square of its longer side. -/
def Move.turnCost : Move → ℝ
  | .ofVertical m => m.turnCost
  | .horizontal _ => 0

/-- A shear costs the total variation of its profile on one closed period. -/
def Move.shearCost : Move → ℝ
  | .ofVertical m => m.shearCost
  | .horizontal g => (Turns.Move.shear g).shearCost

/-- The composition of a finite word, starting at the first entry. -/
def compose (ms : List Move) (z : Turns.TwoTorus) : Turns.TwoTorus :=
  ms.foldl (fun p m => m.map p) z

/-- The sum $ρ$ of the turn costs. -/
def turnCost (ms : List Move) : ℝ := (ms.map Move.turnCost).sum

/-- The sum $σ$ of the shear costs in both directions. -/
def shearCost (ms : List Move) : ℝ := (ms.map Move.shearCost).sum

/-- The cost $A = ρ + σ$ of the word. -/
def cost (ms : List Move) : ℝ := turnCost ms + shearCost ms

/-- A strengthening of Proposition 2, equation (1), for the positive part of the logarithm. -/
def PairsBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ μ : Measure (Turns.TwoTorus × Turns.TwoTorus), Turns.MarginalsLe μ →
    ∫ p, max 0 (Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) /
      Turns.truncDist ε p.1 p.2)) ∂μ ≤
      10 * turnCost ms + (μ.real univ + 220 * cost ms) * Real.log (5 + 2 * Real.log (1 / ε))

/-- Theorem 1. A word carrying the lower half band close to a Borel set mixed at scale $ε$
has cost at least $(κ/6400)L/\log L$. -/
def LowerBound : Prop :=
  ∀ κ ε : ℝ, 0 < κ → κ < 1 / 2 → 0 < ε → ε ≤ Real.exp (-16) →
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) →
  ∀ E : Set Turns.TwoTorus, MeasurableSet E → Turns.Mixed E κ ε →
    volume.real ((compose ms '' Turns.stripes 1) ∆ E) ≤ κ / 8 →
      κ / 6400 * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤ cost ms

/-- The construction from Proposition 2 of *Mixing by turns and shears*, used in the
sharpness paragraph following Theorem 1 of the two-direction paper. -/
def ConstructionCost : Prop :=
  ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧
    cost ms ≤ 2 * B + 15 * J + 3 ∧
    volume ((compose ms '' Turns.stripes 1) ∆ Turns.stripes (1 / (B ^ J : ℕ))) = 0

/-- A corollary of the positive-logarithm form of Proposition 2 using the bound of one on
the mass of the coupling. -/
def PairsBoundCoarse : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (ms : List Move)
    (hms : ∀ m ∈ ms, m.Valid) {μ : Measure (Turns.TwoTorus × Turns.TwoTorus)}
    (hμ : Turns.MarginalsLe μ),
    (∫ p, max 0 (Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) /
      Turns.truncDist ε p.1 p.2)) ∂μ) ≤
      400 * (1 + cost ms) * (1 + Real.log (1 + Real.log (1/ε)))

/-- Sharpness after Theorem 1. For each fixed mixing fraction the upper bound has order $L / \log L$ at every
sufficiently small radius. -/
def Sharpness : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
    ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧ Turns.Mixed (compose ms '' Turns.stripes 1) κ ε ∧
      cost ms ≤ C * Real.log (1 / ε) / Real.log (Real.log (1 / ε))

end Bressan.TwoDirections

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

/-- The base points admitting the two lengths in (5). Each Boolean selects a forward interval
when true and a backward interval when false. -/
def incrementSet (a b : ℝ × ℝ → ℝ) (k : ℝ) (uForward vForward : Bool) : Set (ℝ × ℝ) :=
  {p | ∃ ℓ > 0, ∃ h > 0,
    h ≤ k * oneSidedIncrement (fun u => a (u, p.2)) p.1 ℓ uForward ∧
    ℓ ≤ k * oneSidedIncrement (fun v => b (p.1, v)) p.2 h vForward}

/-- The orientation-dependent bound in the proof of Lemma 4, Section 4.1.
The lemma states the common upper bound $6k\max(J_1,J_2)+4k^2J_3$. -/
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

/-! ## Variation on closed intervals along a word of shears -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Bressan.TwoDirections

/-- A right-continuous periodic step profile. The base value is the limit from the left at zero.
The cuts in one period have distinct positions, and the signed jumps sum to zero. -/
structure StepProfile where
  base : ℝ
  cuts : Finset ℝ
  jump : ℝ → ℝ
  cuts_mem : ∀ p ∈ cuts, p ∈ Ico 0 1
  sum_jump : ∑ p ∈ cuts, jump p = 0

/-- The value of the profile, including the jump at a cut on its right-hand side. -/
def StepProfile.value (g : StepProfile) (x : ℝ) : ℝ :=
  g.base + ∑ p ∈ g.cuts, if p ≤ Int.fract x then g.jump p else 0

/-- Total variation in one period, including the jump at zero. -/
def StepProfile.variation (g : StepProfile) : ℝ :=
  ∑ p ∈ g.cuts, |g.jump p|

/-- Variation measure of the closed interval from `x-r` to `x+r`. A cut at `p` contributes once
for each integer `n` with `x-r ≤ p+n ≤ x+r`. -/
def StepProfile.bandMass (g : StepProfile) (x r : ℝ) : ℝ :=
  ∑ p ∈ g.cuts, |g.jump p| * (Finset.Icc ⌈x - r - p⌉ ⌊x + r - p⌋).card

/-- A vertical or horizontal shear with a periodic step profile. -/
inductive StepShear
  | vertical (g : StepProfile)
  | horizontal (g : StepProfile)

/-- The torus map of a step shear. -/
def StepShear.map : StepShear → Turns.TwoTorus → Turns.TwoTorus
  | .vertical g, (x, y) => (x, y + (g.value (AddCircle.equivIco 1 0 x) : UnitAddCircle))
  | .horizontal g, (x, y) => (x + (g.value (AddCircle.equivIco 1 0 y) : UnitAddCircle), y)

/-- The sum of the vertical variations in a period. -/
def verticalVariation : List StepShear → ℝ
  | [] => 0
  | .vertical g :: ms => g.variation + verticalVariation ms
  | .horizontal _ :: ms => verticalVariation ms

/-- The sum of the horizontal variations in a period. -/
def horizontalVariation : List StepShear → ℝ
  | [] => 0
  | .vertical _ :: ms => horizontalVariation ms
  | .horizontal g :: ms => g.variation + horizontalVariation ms

/-- The vertical band mass `V_z(d)`, measured at the first coordinate before each vertical shear. -/
def verticalBand : List StepShear → Turns.TwoTorus → ℝ → ℝ
  | [], _, _ => 0
  | .vertical g :: ms, z, d =>
    g.bandMass (AddCircle.equivIco 1 0 z.1) d + verticalBand ms ((StepShear.vertical g).map z) d
  | .horizontal g :: ms, z, d => verticalBand ms ((StepShear.horizontal g).map z) d

/-- The horizontal band mass `H_z(e)`, measured at the second coordinate before each horizontal shear. -/
def horizontalBand : List StepShear → Turns.TwoTorus → ℝ → ℝ
  | [], _, _ => 0
  | .vertical g :: ms, z, e => horizontalBand ms ((StepShear.vertical g).map z) e
  | .horizontal g :: ms, z, e =>
    g.bandMass (AddCircle.equivIco 1 0 z.2) e + horizontalBand ms ((StepShear.horizontal g).map z) e

/-- The set `E_c` of starts with positive radii satisfying both inequalities in (2). -/
def shearWitnessSet (ms : List StepShear) (c : ℝ) : Set Turns.TwoTorus :=
  {z | ∃ d > 0, ∃ e > 0, e ≤ c * verticalBand ms z d ∧ d ≤ c * horizontalBand ms z e}

/-- Lemma 3. With $k=6c$ the coefficient $37+48k+16k^2$ equals the paper's
$37+288c+576c^2$. Its value at $c=2$ is $2917$. -/
def ShearAreaBound : Prop :=
  ∀ (ms : List StepShear) (c : ℝ), 0 < c →
    let V := verticalVariation ms
    let H := horizontalVariation ms
    let k := 6 * c
    MeasurableSet (shearWitnessSet ms c) ∧
      volume.real (shearWitnessSet ms c) ≤ (37 + 48 * k + 16 * k ^ 2) * V * H ∧
      volume.real (shearWitnessSet ms 2) ≤ 2917 * V * H

end Bressan.TwoDirections

namespace Bressan.ShortPaper

/-- The projection of the Euclidean plane onto the unit torus. -/
def project (p : Plane) : Turns.TwoTorus :=
  ((p 0 : UnitAddCircle), (p 1 : UnitAddCircle))

/-- The derivative of a test function in coordinate direction `i`. -/
def coordinateDerivative (g : Plane → ℝ) (i : Fin 2) (p : Plane) : ℝ :=
  fderiv ℝ g p (EuclideanSpace.single i 1)

/-- The inhomogeneous Sobolev norm of a smooth periodic test function. -/
def testNorm (g : Plane → ℝ) : ℝ :=
  Real.sqrt (∫ p in unitCell, g p ^ 2 + ∑ i : Fin 2, coordinateDerivative g i p ^ 2)

/-- Pairing of the centered indicator of a periodic set with a test function. -/
def pairing (E : Set Plane) (g : Plane → ℝ) : ℝ :=
  ∫ p in unitCell, (E.indicator (fun _ => (1 : ℝ)) p - 1 / 2) * g p

end Bressan.ShortPaper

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

namespace Bressan.Turns

theorem lower_bound : LowerBound := sorry

theorem construction_cost : ConstructionCost := sorry

theorem stripes_lower_bound : StripesLowerBound := sorry

theorem pairs_bound : PairsBound := sorry

end Bressan.Turns

namespace Bressan.TwoDirections

open Set MeasureTheory

theorem increments_bound : IncrementsBound := sorry

theorem shear_area_bound : ShearAreaBound := sorry

theorem pairs_bound : PairsBound := sorry

theorem pairs_bound_coarse : PairsBoundCoarse := sorry

theorem lower_bound : LowerBound := sorry

theorem construction_cost : ConstructionCost := sorry

theorem sharpness : Sharpness := sorry

end Bressan.TwoDirections

namespace Bressan.ShortPaper

open scoped ContDiff symmDiff

/-- Theorem 1.1, with the disk estimate and the dual Sobolev estimate for the same flow. -/
theorem theorem_1_1 :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∃ X : IncompressibleFlow,
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
        cost X ≤ C * Chord.logScale ε / Real.log (Chord.logScale ε) ∧
        (∀ p : Plane, Chord.deviation X ε p ≤ ε) ∧
        ∀ g : Plane → ℝ, ContDiff ℝ ∞ g → (∀ p k, g (p + lattice k) = g p) →
          |pairing (finalColor X) g| ≤ ε * testNorm g := sorry

/-- Theorem 1.2, with a scale cutoff independent of the mixing fraction. -/
theorem theorem_1_2 :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ κ ∈ Ioo 0 (1 / 2 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ η ∈ Icc 0 (κ / 8),
        ∀ ms : List Turns.Move, (∀ m ∈ ms, m.Valid) →
        ∀ E : Set Turns.TwoTorus, NullMeasurableSet E volume → Turns.Mixed E κ ε →
          volume.real ((Turns.compose ms '' Turns.stripes 1) ∆ E) ≤ η →
          c * κ * Chord.logScale ε ≤
            Turns.shearCost ms + (1 + Real.log (Chord.logScale ε)) * Turns.turnCost ms := sorry

/-- Proposition 2.1, the cost of the discrete construction. -/
theorem proposition_2_1 : Turns.ConstructionCost := sorry

/-- Lemma 3.1, smooth realization of a turn on any open torus rectangle. -/
theorem lemma_3_1 :
    ∃ C > (0 : ℝ), ∀ (a₁ a₂ s₁ s₂ : ℝ) (k : Turns.TurnKind),
      (Turns.Move.turn a₁ a₂ s₁ s₂ k).Valid → ∀ η > (0 : ℝ),
        ∃ (X : IncompressibleFlow) (G : Set Turns.TwoTorus),
          MeasurableSet G ∧ volume.real G < η ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
          (∀ t p, t ∉ Icc (0 : ℝ) 1 ∨ project p ∉ Turns.rect a₁ a₂ s₁ s₂ →
            X.velocity t p = 0) ∧
          (∀ p, project p ∉ G →
            project (X.trajectory 1 p) = (Turns.Move.turn a₁ a₂ s₁ s₂ k).map (project p)) ∧
          cost X ≤ C * max s₁ s₂ ^ 2 := sorry

end Bressan.ShortPaper
