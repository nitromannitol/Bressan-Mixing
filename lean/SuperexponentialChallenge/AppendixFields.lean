import SuperexponentialChallenge.Appendix

-- A verbatim copy of `Superexponential/AppendixFields.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# The fields of the proof of Lemma A.1

The proof of Lemma A.1 (`l.turn`) uses explicit fields.

* For the shift of the column `([α, β] × ℝ) mod ℤ²` by `s`, the field `shiftField α β s` is
  `(0, s)` on the column and `0` elsewhere, and its flow is `x + t v(x)`.
* For the turn of the open square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)`, write `y` for the representative
  in `[-1/2, 1/2)²` of `z - c`, where `c` is the center of the square. The field `turnField` is
  `(-∂₂G, ∂₁G)` with `G(y) = min(max(|y₁|, |y₂|), ℓ/2)²`: it is `(0, 2 y₁)` where
  `|y₂| < |y₁| < ℓ/2`, `(-2 y₂, 0)` where `|y₁| ≤ |y₂| < ℓ/2`, and `0` outside the square, for a
  counterclockwise turn, and its negative for a clockwise turn. Its flow moves each point at
  `∞`-distance `r < ℓ/2` from the center along the boundary of the square of half-side `r` at
  speed `2r`, so it turns the square by a quarter turn in time one.

The proof is split into four statements: for each kind of move, the properties of the field
(`ShiftFieldStatic`, `TurnFieldStatic`) and its flow (`ShiftFieldFlow`, `TurnFieldFlow`).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Superexponential

/-- The field of the shift of the column `([α, β] × ℝ) mod ℤ²` by `s`: `(0, s)` on the column and
`0` elsewhere. -/
def shiftField (α β s : ℝ) (z : TwoTorus) : Plane :=
  open scoped Classical in
  if z ∈ column α β then WithLp.toLp 2 ![0, s] else 0

/-- The representative in `[-1/2, 1/2)²` of `z - c`. -/
def centered (c z : TwoTorus) : ℝ × ℝ :=
  ((AddCircle.equivIco 1 (-(1/2)) (z.1 - c.1) : ℝ), (AddCircle.equivIco 1 (-(1/2)) (z.2 - c.2) : ℝ))

/-- The center of the square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)`, on the torus. -/
def turnCenter (a₁ a₂ ℓ : ℝ) : TwoTorus :=
  (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle))

/-- The field `±(-∂₂G, ∂₁G)` of the turn of the square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)`, with
`G(y) = min(max(|y₁|, |y₂|), ℓ/2)²` in the coordinates `y` centered at the center of the square;
the sign is `+` for a counterclockwise turn. -/
def turnField (a₁ a₂ ℓ : ℝ) (ccw : Bool) (z : TwoTorus) : Plane :=
  let y := centered (turnCenter a₁ a₂ ℓ) z
  let σ : ℝ := if ccw then 1 else -1
  if max |y.1| |y.2| < ℓ / 2 then
    if |y.2| < |y.1| then WithLp.toLp 2 ![0, σ * (2 * y.1)]
    else WithLp.toLp 2 ![σ * (-(2 * y.2)), 0]
  else 0

/-- The field of a shift is bounded, measurable and divergence-free, with `|Dv|(𝕋²) ≤ 2|s|`. -/
def ShiftFieldStatic : Prop :=
  ∀ α β s : ℝ, α ≤ β → β ≤ α + 1 →
    Measurable (shiftField α β s) ∧ (∀ z, ‖shiftField α β s z‖ ≤ |s|) ∧
      DivergenceFree (shiftField α β s) ∧
      totalVariation (shiftField α β s) ≤ ENNReal.ofReal (2 * |s|)

/-- The shift is, almost everywhere, the time-one map of a regular Lagrangian flow of its field. -/
def ShiftFieldFlow : Prop :=
  ∀ α β s : ℝ, α ≤ β → β ≤ α + 1 →
    ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (shiftField α β s ∘ project) X ∧
      ∀ᵐ x, project (X 1 x) = (Move.shift α β s).map (project x)

/-- The field of a turn of a square of side `ℓ` is bounded, measurable and divergence-free, with
`|Dv|(𝕋²) ≤ 8 ℓ²`. -/
def TurnFieldStatic : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 →
    Measurable (turnField a₁ a₂ ℓ ccw) ∧ (∀ z, ‖turnField a₁ a₂ ℓ ccw z‖ ≤ ℓ) ∧
      DivergenceFree (turnField a₁ a₂ ℓ ccw) ∧
      totalVariation (turnField a₁ a₂ ℓ ccw) ≤ ENNReal.ofReal (8 * ℓ ^ 2)

/-- The turn is, almost everywhere, the time-one map of a regular Lagrangian flow of its field. -/
def TurnFieldFlow : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 →
    ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (turnField a₁ a₂ ℓ ccw ∘ project) X ∧
      ∀ᵐ x, project (X 1 x) = (Move.turn a₁ a₂ ℓ ccw).map (project x)

/-- Lemma A.1 follows from the four statements on the fields and their flows. -/
theorem movesAreFlows_of_fields (hS : ShiftFieldStatic) (hSF : ShiftFieldFlow)
    (hT : TurnFieldStatic) (hTF : TurnFieldFlow) : MovesAreFlows := by
  intro m hm
  cases m with
  | shift α β s =>
    obtain ⟨h₁, h₂⟩ := hm
    obtain ⟨meas, bd, div, tv⟩ := hS α β s h₁ h₂
    obtain ⟨X, hX, one⟩ := hSF α β s h₁ h₂
    refine ⟨shiftField α β s, meas, ⟨|s|, bd⟩, div, tv.trans ?_, X, hX, one⟩
    apply ENNReal.ofReal_le_ofReal
    simp only [Move.cost]
    nlinarith [abs_nonneg s]
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h₁, h₂⟩ := hm
    obtain ⟨meas, bd, div, tv⟩ := hT a₁ a₂ ℓ ccw h₁ h₂
    obtain ⟨X, hX, one⟩ := hTF a₁ a₂ ℓ ccw h₁ h₂
    exact ⟨turnField a₁ a₂ ℓ ccw, meas, ⟨ℓ, bd⟩, div, by simpa [Move.cost] using tv, X, hX, one⟩

end Superexponential
