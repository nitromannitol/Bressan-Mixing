# Task B-w1, part 2: the turn flow on the plane compresses measure at most nine times

(Rules of `common.md` apply. Append a "Part 2" section to `w1-report.md`.)

## Goal

In new files `lean/Superexponential/TurnFlowPlane.lean` (and `TurnFlowPlane*.lean` if needed),
with helper declarations in the namespace `Superexponential.TurnFlowPlane` (to avoid name clashes
with other files), prove
```lean
theorem turnFlowCompression_of_centered (H : CenteredTurnFlowRegular) : TurnFlowCompression
```
Both statements are fixed, at the end of `lean/Superexponential/TurnFlowDefs.lean` (read the whole
file; do not edit it):
```lean
def CenteredTurnFlowRegular : Prop :=
  ∀ (ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set (ℝ × ℝ),
    MeasurableSet B →
      volume (centeredTurnFlow ℓ ccw t ⁻¹' B ∩ (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2))) ≤
        9 * volume B

def TurnFlowCompression : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set Plane,
    MeasurableSet B → volume (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B) ≤ 9 * volume B
```
(Another worker proves `CenteredTurnFlowRegular`; you take it as the hypothesis `H`. A third
worker proves the other properties of `turnFlow` in `TurnFlowPath.lean`, `TurnFlowCentered.lean`, …;
you may import those files if they help, but they are work in progress: prefer your own lemmas.)

## Route

Let `c = (a₁ + ℓ/2, a₂ + ℓ/2) ∈ Plane` and, for `n ∈ ℤ²`, the cell `K n = c + lattice n + [-1/2, 1/2)²`.
1. The cells are disjoint and cover the plane (`n = (⌊x₀ - c₀ + 1/2⌋, ⌊x₁ - c₁ + 1/2⌋)`).
2. For `x ∈ K n`, `centered (turnCenter a₁ a₂ ℓ) (project x) = (x₀ - c₀ - n₀, x₁ - c₁ - n₁)` (use
   `AddCircle.equivIco` / `toIcoMod` lemmas; you proved similar facts in `TurnFieldTorus.lean`,
   e.g. `centered_pl`), so `turnFlow t x = c + n + Y (x - c - n)` with `Y = centeredTurnFlow ℓ ccw t`.
3. `Y` maps the centered cell `[-1/2, 1/2)²` into itself (inside the open square of half-side
   `ℓ/2 ≤ 1/2` it keeps `supNorm` — `supNorm (squarePath w) = 1` for the `w` that occur — and outside it
   is the identity). Hence `turnFlow t` maps `K n` into `K n`, and
   `turnFlow t ⁻¹' B ∩ K n = turnFlow t ⁻¹' (B ∩ K n) ∩ K n`, whose volume is (translate by `c + n`,
   which preserves volume, and pass to `ℝ × ℝ` by a measure-preserving equivalence such as
   `Smoothing.Shear.coords`) at most `9 · volume (B ∩ K n)` by `H`.
4. Sum over `n ∈ ℤ²` (`measure_iUnion` for the disjoint cells, or `measure_iUnion_le` plus
   `tsum`): `volume (turnFlow t ⁻¹' B) ≤ ∑ₙ 9 · volume (B ∩ K n) = 9 · volume B`.
   (Measurability: `turnFlow t` is measurable; if you prefer to avoid it, use outer-measure
   subadditivity `measure_iUnion_le` for the upper bound and countable additivity only for
   `B ∩ K n`, which is measurable.)
