import Mathlib

-- A verbatim copy of `Superexponential/Statement.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# *Superexponential mixing with shears and rotations*: the main statements

This library formalizes the paper *Superexponential mixing with shears and rotations*
(A. Bou-Rabee and W. Cooperman), `paper/bressan.tex`. It imports only Mathlib.

This file defines the setting and states the two main results: Theorem 1.2 (`t.main`) as `Main`
and Proposition 1.3 (`p.discrete`) as `Discrete`, with the moves of Section 1.1 (`s.super`).

## The moves

The torus is `TwoTorus = UnitAddCircle × UnitAddCircle`, with its Haar measure of total mass one.
A *shift* moves the column `([α, β] × ℝ) mod ℤ²` up by `s` (down if `s < 0`) and costs `2 |s|`. A
*turn* rotates the open square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)` by a quarter turn about its center,
counterclockwise or clockwise, fixes every other point, and costs `ℓ²`. A sequence of moves is a
list, made from its first element to its last.

## Flows

Theorem 1.2 is stated for the periodic lift to the plane `Plane = ℝ²`. A flow is an
`IncompressibleFlow`: a smooth `ℤ²`-periodic velocity together with its smooth `ℤ²`-equivariant
trajectories, which start at the identity, solve the flow equation on `[0, 1]` and have Jacobian
one there. Its cost `cost` is `∫₀¹ ∫_{[0,1)²} |D_x b(t, p)| dp dt` with the Frobenius norm. The
initial set is the open lower half band `halfBand = {0 < frac(p₂) < 1/2}`, which differs from
`A = A_1` by a null set. The balls are Euclidean disks in the plane, of area `π ε²`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff ContDiff

namespace Superexponential

/-! ## The torus and the moves of Section 1.1 -/

/-- The torus `(ℝ/ℤ)²`. -/
abbrev TwoTorus := UnitAddCircle × UnitAddCircle

/-- The rows of period `h`, `A_h = {0 ≤ y mod h < h/2}`, for `1/h` a positive integer; the height
`y` is taken in `[0, 1)`. In particular `stripes 1` is the lower half `A = A_1`. -/
def stripes (h : ℝ) : Set TwoTorus :=
  {z | Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) < 1/2}

/-- The column `([α, β] × ℝ) mod ℤ²` of the torus. -/
def column (α β : ℝ) : Set TwoTorus := {z | ∃ t ∈ Icc α β, (t : UnitAddCircle) = z.1}

/-- The image in the torus of the open square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)` of the plane. -/
def square (a₁ a₂ ℓ : ℝ) : Set TwoTorus :=
  (fun p : ℝ × ℝ => ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) ''
    (Ioo a₁ (a₁ + ℓ) ×ˢ Ioo a₂ (a₂ + ℓ))

/-- The quarter turn about `c`: `z ↦ c + R(z - c)` with `R(u, v) = (-v, u)` if `ccw` and
`R(u, v) = (v, -u)` otherwise. -/
def quarterTurn (ccw : Bool) (c z : TwoTorus) : TwoTorus :=
  if ccw then (c.1 - (z.2 - c.2), c.2 + (z.1 - c.1))
  else (c.1 + (z.2 - c.2), c.2 - (z.1 - c.1))

/-- The moves of Section 1.1: `shift α β s` moves the column `([α, β] × ℝ) mod ℤ²` up by `s`, and
`turn a₁ a₂ ℓ ccw` rotates the square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)` by a quarter turn,
counterclockwise if `ccw` and clockwise otherwise. -/
inductive Move
  | shift (α β s : ℝ)
  | turn (a₁ a₂ ℓ : ℝ) (ccw : Bool)

/-- A column has width at most one, and a square has side in `(0, 1]`. -/
def Move.Valid : Move → Prop
  | .shift α β _ => α ≤ β ∧ β ≤ α + 1
  | .turn _ _ ℓ _ => 0 < ℓ ∧ ℓ ≤ 1

open scoped Classical in
/-- The map of a move. A shift moves the points of its column vertically and fixes every other
point. A turn rotates the points of its open square about the center and fixes every other
point. -/
def Move.map : Move → TwoTorus → TwoTorus
  | .shift α β s => fun z => if z ∈ column α β then (z.1, z.2 + (s : UnitAddCircle)) else z
  | .turn a₁ a₂ ℓ ccw => fun z =>
      if z ∈ square a₁ a₂ ℓ then
        quarterTurn ccw (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle)) z
      else z

/-- The cost of a move: `2 |s|` for a shift by `s`, and `ℓ²` for a turn of a square of side `ℓ`. -/
def Move.cost : Move → ℝ
  | .shift _ _ s => 2 * |s|
  | .turn _ _ ℓ _ => ℓ ^ 2

/-- The map of a sequence of moves `[ψ₁, …, ψ_N]`, made from the first to the last:
`ψ_N ∘ ⋯ ∘ ψ₁`. -/
def compose (ms : List Move) (z : TwoTorus) : TwoTorus :=
  ms.foldl (fun z m => m.map z) z

/-- The total cost of a sequence of moves. -/
def totalCost (ms : List Move) : ℝ := (ms.map Move.cost).sum

/-! ## Flows on the periodic lift -/

/-- The plane `ℝ²`, with the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The integer translation by `k`. -/
def lattice (k : Fin 2 → ℤ) : Plane := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The unit cell `[0, 1)²`. -/
def unitCell : Set Plane := {p | ∀ i, p i ∈ Ico 0 1}

/-- The open lower half band `{0 < frac(p₂) < 1/2}`, the periodic lift of `A` up to a null set. -/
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

/-- The Frobenius norm of a linear map of the plane. -/
def gradientSize (L : Plane →L[ℝ] Plane) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2)

/-- The cost `‖D_x b‖_{L¹} = ∫₀¹ ∫_{[0,1)²} |D_x b(t, p)| dp dt` of a flow. -/
def cost (X : IncompressibleFlow) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)

/-- The divergence of a vector field on the plane at a point, the trace of its differential. -/
def divergence (f : Plane → Plane) (p : Plane) : ℝ :=
  LinearMap.trace ℝ Plane (fderiv ℝ f p).toLinearMap

/-- The image of the initial set at time one, `Φ(1, A)`. -/
def finalColor (X : IncompressibleFlow) : Set Plane := X.trajectory 1 '' halfBand

/-- The distance from one half of the fraction `|B ∩ Φ(1, A)| / |B|` for the ball `B` of radius
`r` centered at `p`. -/
def deviation (X : IncompressibleFlow) (r : ℝ) (p : Plane) : ℝ :=
  |volume.real (Metric.ball p r ∩ finalColor X) / (Real.pi * r ^ 2) - 1/2|

/-! ## The main results -/

/-- Proposition 1.3 (`p.discrete`): there is `C > 0` such that for all `n, J ∈ ℕ` with `n ≥ 1`
there is a sequence of shifts and turns of total cost at most `C (n + J)` that carries `A = A_1` to
`A_h`, up to a null set, for some `h ≤ n^{-J}` with `1/h` an integer. Here `h = 1/N`. -/
def Discrete : Prop :=
  ∃ C > (0 : ℝ), ∀ n J : ℕ, 1 ≤ n →
    ∃ ms : List Move, (∀ m ∈ ms, m.Valid) ∧ totalCost ms ≤ C * (n + J) ∧
      ∃ N : ℕ, (n : ℝ) ^ J ≤ N ∧
        volume ((compose ms '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0

/-- Theorem 1.2 (`t.main`): there is `C > 0` such that for every `M ≥ 1` there is a smooth
divergence-free velocity field `b` with `‖D_x b‖_{L¹} ≤ C M` whose flow satisfies
`| |B ∩ Φ(1, A)| / |B| - 1/2 | ≤ ε` for every ball `B` of radius `ε = e^{-M log M}`. -/
def Main : Prop :=
  ∃ C > (0 : ℝ), ∀ M : ℝ, 1 ≤ M →
    ∃ X : IncompressibleFlow,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
      cost X ≤ C * M ∧
      ∀ p : Plane, deviation X (Real.exp (-(M * Real.log M))) p ≤ Real.exp (-(M * Real.log M))

end Superexponential
