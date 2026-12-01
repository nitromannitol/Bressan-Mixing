import Superexponential.Statement

/-! # Definitions of the earlier formalization used by the smoothing files

The files of `Superexponential/Smoothing/` are adapted from an earlier formalization of
related results. This file collects the definitions they use beyond those of
`Superexponential.Statement`: the plane stripes, the torus moves of turns and vertical shears
with their costs, and the projection of the plane onto the torus.

Adapted from `lean/Bressan/Statement.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace Superexponential.Smoothing

theorem gradientSize_nonneg (L : Plane →L[ℝ] Plane) : 0 ≤ gradientSize L :=
  Real.sqrt_nonneg _

def mixed (A : Set Plane) (κ ε : ℝ) : Prop :=
  ∀ p : Plane,
    let K := Metric.ball p ε
    κ * volume.real K ≤ volume.real (K ∩ A) ∧ κ * volume.real K ≤ volume.real (K \ A)

def fraction : ℝ := 1 / (64 * Real.pi)

theorem fraction_mem : fraction ∈ Ioo 0 (1/2 : ℝ) := by
  have hp := Real.pi_gt_three
  constructor
  · exact one_div_pos.mpr (by positivity)
  · unfold fraction
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- The stripes `{0 ≤ y mod d < d/2}` of the paper on Conjecture 1, lifted to the plane. -/
def lowerStripes (d : ℝ) : Set Plane := {p | Int.fract (p 1 / d) < 1/2}

/-- The stripes `{0 < y mod d < d/2}` of the paper on Conjecture 2, lifted to the plane. -/
def stripes (d : ℝ) : Set Plane := {p | Int.fract (p 1 / d) ∈ Ioo 0 (1/2 : ℝ)}

end Superexponential.Smoothing

/-! ## Mixing by turns and shears

The paper *Mixing by turns and shears* studies compositions of turns of rectangles and vertical
shears on the torus `𝕋² = (ℝ/ℤ)²`, represented here by `UnitAddCircle × UnitAddCircle` with its
Haar measure of total mass one. The distance on the torus is the Euclidean one,
`d(z, w) = √(d(x, x')² + d(y, y')²)`, where `d` on `ℝ/ℤ` is the distance to the nearest integer of
the difference. -/
namespace Superexponential.Smoothing.Turns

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

end Superexponential.Smoothing.Turns

namespace Superexponential.Smoothing.ShortPaper

/-- The projection of the Euclidean plane onto the unit torus. -/
def project (p : Plane) : Turns.TwoTorus :=
  ((p 0 : UnitAddCircle), (p 1 : UnitAddCircle))

end Superexponential.Smoothing.ShortPaper
