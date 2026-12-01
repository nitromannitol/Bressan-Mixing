import Mathlib

/-!
# The statements of *Superexponential mixing with shears and rotations* checked by comparator

This file imports only Mathlib. It states, with `sorry` in place of the proofs, the theorems
listed in `comparator-superexponential.json`. The comparator
(https://github.com/leanprover/comparator) checks that every definition used in these statements is
identical here and in the library `Superexponential`, that the proofs in
`SuperexponentialSolution.lean` use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`,
and that the Lean kernel accepts them. A reader who trusts Mathlib therefore needs to read only this
file to know what is proved about the paper `paper/bressan.tex`.

The definitions are copied verbatim, each block from the file of `Superexponential/` named in its
heading, in the order of their dependencies: the setting and the statements of Theorem 1.2 and
Proposition 1.3 (`Statement.lean`), the projection of the plane onto the torus (`Torus.lean`), the
notions of Lemma A.1 (`Appendix.lean`) and the moves and sequences of Section 2
(`Section2/Defs.lean`). This also fixes the names of the auxiliary lemmas that Lean generates for
the definitions. The statements follow: those of Section 2 (`Section2.lean`), Proposition 1.3
(`Discrete.lean`), Lemma A.1 (`AppendixProof.lean`) and Theorem 1.2 (`Main.lean`).
-/

/-! ## `Superexponential/Statement.lean` -/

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

end

/-! ## `Superexponential/Torus.lean` -/

/-!
# The projection of the plane onto the torus

The flows of `Superexponential.Statement` live on the plane and are `ℤ²`-periodic; the moves live
on the torus. The projection `project : Plane → TwoTorus` relates the two.
-/

noncomputable section

namespace Superexponential

/-- The projection of the plane onto the torus, `p ↦ p mod ℤ²`. -/
def project (p : Plane) : TwoTorus := ((p 0 : UnitAddCircle), (p 1 : UnitAddCircle))

end Superexponential

end

/-! ## `Superexponential/Appendix.lean` -/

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

end

/-! ## `Superexponential/Section2/Defs.lean` -/

/-!
# Section 2: the sequence `refine(D)`

This file defines the moves of Section 2 (`s.stripes`) of the paper and the sequence `refine(D)` of
the recursion (2.1) (`e.recursion`).

Fix an even `n ≥ 2` and `J ∈ ℕ`, and let `h_min = n^{-J}` (`hmin n J`). The columns of Section 2
are the columns `D = ([a, a + w] × ℝ) mod ℤ²` of width `w = n^m h_min` (`width n J m`), for a
level `m ∈ {0, …, J}`. A column of level `m + 1` with left edge `a` is cut into the `n` columns
`D_i = ([x_i, x_i + ℓ] × ℝ) mod ℤ²`, `i = 1, …, n`, of width `ℓ = w / n = n^m h_min`, where
`x_i = a + (i - 1)ℓ` (`subLeft n J m a i`). On them we use the moves

* `shift(D_i)` (`shiftSub n J m a i`), which moves the right half of `D_i` down by `w/2`;
* `turn(D_i)` (`turnSub n J m a i`), which turns each square of side `ℓ` in `D_i` with lower edge
  `y ∈ ℓℤ` by a quarter turn, counterclockwise if `y mod w < w/2` and clockwise otherwise;
* `swap(D_i)` (`swapSub n J m a i`), which turns each square of side `ℓ` with lower edge in `ℓℤ`
  by a half turn in the columns of width `ℓ` whose left edges lie at `-ℓ/2`, `ℓ/2`, `0`, `-ℓ/2`,
  `ℓ/2` from `x_i`, in this order. A half turn is two counterclockwise quarter turns.

The sequence `refine n J m a` is `refine(D)` for the column of level `m` with left edge `a`, and
`direct n J m a` is the direct order (2.3) (`e.direct`) for the column of level `m + 1` with left
edge `a`.

The torus has `1/ℓ = n^{J - m}` (`rows n J m`) rows of squares of side `ℓ`, with lower edges
`0, ℓ, …, 1 - ℓ`; we list the moves of `turn(D_i)` and of each column of `swap(D_i)` from the
bottom row to the top one. These moves have pairwise disjoint supports within a column, so the
order does not matter; it is the order of the programs `research/section2-audit-sol/check.py` and
`research/section2-symbolic-sol/check.py`.
-/

noncomputable section

open Set

namespace Superexponential

/-- The finest scale `h_min = n^{-J}`. -/
def hmin (n J : ℕ) : ℝ := 1 / (n : ℝ) ^ J

/-- The width `n^m h_min` of the columns of level `m`. The columns of Section 2 have widths
`h_min, n h_min, …, 1`, that is, levels `m = 0, 1, …, J`. -/
def width (n J m : ℕ) : ℝ := (n : ℝ) ^ m * hmin n J

/-- The number `1/ℓ = n^{J - m}` of squares of side `ℓ = n^m h_min` in a column of width `ℓ`. -/
def rows (n J m : ℕ) : ℕ := n ^ (J - m)

/-- The open column `((α, β) × ℝ) mod ℤ²`. -/
def openColumn (α β : ℝ) : Set TwoTorus := {z | ∃ t ∈ Ioo α β, (t : UnitAddCircle) = z.1}

/-- The set `G` of the points of the torus with neither coordinate in `(h/2)ℤ mod 1`. For
`h = h_min` every move of Section 2 maps `G` to itself, `G` has full measure, and all of Section 2
holds on `G` point by point. -/
def generic (h : ℝ) : Set TwoTorus :=
  {z | ∀ k : ℤ, z.1 ≠ ((k * (h / 2) : ℝ) : UnitAddCircle) ∧
    z.2 ≠ ((k * (h / 2) : ℝ) : UnitAddCircle)}

/-- The quarter turns of the `K` squares `(b, b + ℓ) × (jℓ, jℓ + ℓ)`, `j = 0, …, K - 1`, from
bottom to top; the `j`th one is counterclockwise if `ccw j` and clockwise otherwise. -/
def quarterTurns (b ℓ : ℝ) (K : ℕ) (ccw : ℕ → Bool) : List Move :=
  (List.range K).map fun j : ℕ => .turn b ((j : ℝ) * ℓ) ℓ (ccw j)

/-- The half turns of the `K` squares `(b, b + ℓ) × (jℓ, jℓ + ℓ)`, `j = 0, …, K - 1`, from bottom
to top, each made as two counterclockwise quarter turns. -/
def halfTurns (b ℓ : ℝ) (K : ℕ) : List Move :=
  (List.range K).flatMap fun j : ℕ =>
    [.turn b ((j : ℝ) * ℓ) ℓ true, .turn b ((j : ℝ) * ℓ) ℓ true]

/-- The left edge `x_i = a + (i - 1)ℓ` of the subcolumn `D_i`, `i = 1, …, n`, of the column `D` of
level `m + 1` (width `w = n^{m+1} h_min`) with left edge `a`; here `ℓ = w/n = n^m h_min`. -/
def subLeft (n J m : ℕ) (a : ℝ) (i : ℕ) : ℝ := a + ((i : ℝ) - 1) * width n J m

/-- `shift(D_i)`: the shift of the right half `([x_i + ℓ/2, x_i + ℓ] × ℝ) mod ℤ²` of `D_i` down by
`w/2`. It costs `w`. -/
def shiftSub (n J m : ℕ) (a : ℝ) (i : ℕ) : Move :=
  .shift (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m)
    (-(width n J (m + 1) / 2))

/-- `turn(D_i)`: the quarter turns of the squares of side `ℓ` in `D_i` with lower edge `y ∈ ℓℤ`,
counterclockwise if `y mod w < w/2` and clockwise otherwise. It costs `ℓ`. -/
def turnSub (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  quarterTurns (subLeft n J m a i) (width n J m) (rows n J m) fun j : ℕ =>
    decide (Int.fract ((j : ℝ) * width n J m / width n J (m + 1)) < 1 / 2)

/-- `swap(D_i)`: the half turns of the squares of side `ℓ` with lower edge in `ℓℤ` in the columns
of width `ℓ` whose left edges lie at `-ℓ/2`, `ℓ/2`, `0`, `-ℓ/2`, `ℓ/2` from `x_i`, in this order.
It costs `10ℓ`. -/
def swapSub (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  [-(1 / 2 : ℝ), 1 / 2, 0, -(1 / 2), 1 / 2].flatMap fun c =>
    halfTurns (subLeft n J m a i + c * width n J m) (width n J m) (rows n J m)

/-- `refine(D)` for the column `D = ([a, a + w] × ℝ) mod ℤ²` of level `m`, `w = n^m h_min`.

If `m = 0`, that is `w = h_min`, it is the shift of `([a + w/2, 1] × ℝ) mod ℤ²` down by `nw/2`.
Otherwise it is the recursion (2.1) (`e.recursion`):
`shift(D_n) turn(D_n) refine(D_n) shift(D_{n-1}) turn(D_{n-1})
  ∏_{k=n-1}^{2} (swap(D_k) refine(D_k) swap(D_k) turn(D_{k-1})) refine(D_1)`,
where the product concatenates the moves in order of decreasing `k`. -/
def refine (n J : ℕ) : ℕ → ℝ → List Move
  | 0, a => [.shift (a + hmin n J / 2) 1 (-(n * hmin n J / 2))]
  | m + 1, a =>
      (shiftSub n J m a n :: turnSub n J m a n) ++ refine n J m (subLeft n J m a n) ++
      (shiftSub n J m a (n - 1) :: turnSub n J m a (n - 1)) ++
      ((List.range (n - 2)).reverse.flatMap fun i =>
        swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
          swapSub n J m a (i + 2) ++ turnSub n J m a (i + 1)) ++
      refine n J m (subLeft n J m a 1)

/-- The direct order (2.3) (`e.direct`) for the column `D` of level `m + 1` with left edge `a`:
`shift(D_n) turn(D_n) refine(D_n) shift(D_{n-1}) turn(D_{n-1}) refine(D_{n-1}) ⋯
  shift(D_1) turn(D_1) refine(D_1)`. -/
def direct (n J m : ℕ) (a : ℝ) : List Move :=
  (List.range n).reverse.flatMap fun i =>
    (shiftSub n J m a (i + 1) :: turnSub n J m a (i + 1)) ++ refine n J m (subLeft n J m a (i + 1))

end Superexponential

end

/-! ## The statements of `Superexponential/Section2.lean` -/

/-!
# Section 2 (`s.stripes`): the proof of Proposition 1.3

This file states the results of Section 2 of the paper. The definitions are in
`Superexponential.Section2.Defs`: the finest scale `hmin n J = n^{-J}`, the widths
`width n J m = n^m h_min`, the subcolumns `D_i` with left edges `subLeft n J m a i`, the moves
`shiftSub` (`shift(D_i)`), `turnSub` (`turn(D_i)`) and `swapSub` (`swap(D_i)`), the sequence
`refine n J m a` (`refine(D)`, by the base case and the recursion (2.1)) and the direct order
`direct n J m a` (2.3).

Fix an even `n ≥ 2` and `J`. A column `D = ([a, a + w] × ℝ) mod ℤ²` of level `m` has width
`w = n^m h_min`; we assume that it lies in `[0, 1]`, that is `0 ≤ a` and `a + w ≤ 1`, and for (a)_w,
(2.2) and (2.3) that its left edge `a` is a multiple of `h_min`, as are those of all the columns
that `refine(𝕋²)` uses.

The paper's statements hold up to its conventions on boundaries. Here:

* (b)_w (`refine_fixes_left`, `refine_shifts_right`) and (c)_w (`totalCost_refine_le`) hold
  exactly, with "to the left of `D`" meaning `0 < x < a` and "to the right of `D`" meaning
  `a + w < x < 1`: the line `x = 0` lies in the columns `[a' + w'/2, 1]` of the base case;
* (a)_w, (2.2) and (2.3) hold exactly on the set `generic h_min` of the points with neither
  coordinate in `(h_min/2)ℤ` (`refine_stripes`, `exchange`, `direct_stripes`), which has full
  measure, and (a)_w holds as stated in the paper up to a null set (`refine_image_stripes`).

Step 3 is `refine_eq_direct_shift`: on the generic points of `D`, (2.1) and (2.3) differ by a
vertical shift by a multiple of `w/2`, which maps `A_{h_min}` to itself.

Proposition 1.3 (`Superexponential.discrete`) follows from (a)_1 and (c)_1 for `D = 𝕋²`, in
`Superexponential.Discrete`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- The moves of `refine(D)` are valid: each shift moves a column of width at most one, and each
turn turns a square of side in `(0, 1]`. -/
theorem refine_valid (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    ∀ mv ∈ refine n J m a, mv.Valid := sorry

/-- **(c)_w**: `refine(D)` costs at most `(n + 23m)w`. -/
theorem totalCost_refine_le (hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m := sorry

/-- **(b)_w**, first half: `refine(D)` fixes every point to the left of `D`, that is every point
`(x, y)` with `0 < x < a`. -/
theorem refine_fixes_left (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z := sorry

/-- **(b)_w**, second half: `refine(D)` moves every point to the right of `D`, that is every point
`(x, y)` with `a + w < x < 1`, down by `nw/2`. -/
theorem refine_shifts_right (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle)) := sorry

/-- **(2.2)** (`e.exchange`), on the generic points: for `2 ≤ k ≤ n - 1`,
`swap(D_k) refine(D_k) swap(D_k)` agrees with `shift(D_{k-1}) refine(D_k)` outside the left half
of `D_{k+1}`, and with the identity on the left half of `D_{k+1}`. Here `D` has level `m + 1`, its
subcolumns `D_i` have level `m`, and the left half of `D_{k+1}` is `(x_{k+1}, x_{k+1} + ℓ/2)`. -/
theorem exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z) := sorry

/-- **(2.3)** (`e.direct`), on the generic points: the direct order
`shift(D_n) turn(D_n) refine(D_n) ⋯ shift(D_1) turn(D_1) refine(D_1)` maps a generic point of `D`
to a generic point of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. So it maps
`A_w ∩ D` to a set that agrees with `A_{h_min}` on `D`. Here `D` has level `m + 1`. -/
theorem direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) := sorry

/-- **Step 3**, on the generic points: the images of a generic point of `D` under (2.1) and
under (2.3) differ by a vertical shift by a multiple of `w/2`, which maps `A_{h_min}` to itself.
So the images of `A_w ∩ D` under (2.1) and (2.3) agree on `D`. Here `D` has level `m + 1`. -/
theorem refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 + ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle)) := sorry

/-- **(a)_w**, on the generic points: `refine(D)` maps a generic point of `D` to a generic point
of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m)) := sorry

/-- **(a)_w**: the image of `A_w ∩ D` under `refine(D)` is `A_{h_min} ∩ D`, up to a null set. -/
theorem refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0 := sorry

end Superexponential

end

/-! ## The statements of Proposition 1.3, Lemma A.1 and Theorem 1.2 -/

namespace Superexponential

/-- **Proposition 1.3** (`p.discrete`), proved in `Superexponential/Discrete.lean`. -/
theorem discrete : Discrete := sorry

/-- Lemma A.1 (`l.turn`), proved in `Superexponential/AppendixProof.lean`. -/
theorem movesAreFlows : MovesAreFlows := sorry

/-- Theorem 1.2 (`t.main`), proved in `Superexponential/Main.lean`. -/
theorem main : Main := sorry

end Superexponential
