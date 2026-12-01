# Task B-w1: Lemma A.1 for turns — the field is divergence-free with |Dv| ≤ 8ℓ²

You are a Lean 4 worker. Read `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/common.md` first and follow it. Your report: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/w1-report.md`.

## Context

Lemma A.1 of the paper `~/bressan-lean-B/paper/bressan.tex` (Appendix A, `l.turn`): the turn of a square of side `ℓ` centered at the origin is the flow of `v = (-∂₂G, ∂₁G)` with `G(y) = min(max(|y₁|,|y₂|), ℓ/2)²`, and `|Dv|(𝕋²) = 8ℓ²`. Read `lean/Superexponential/Statement.lean`, `lean/Superexponential/Torus.lean`, `lean/Superexponential/Appendix.lean` (definitions `IsPeriodicTest`, `DivergenceFree`, `totalVariation`) and `lean/Superexponential/AppendixFields.lean` (`centered`, `turnCenter`, `turnField`).

## Your files

`lean/Superexponential/TurnField.lean` and, if needed, more files `lean/Superexponential/TurnField*.lean` (e.g. `TurnFieldSlices.lean` for general slicing lemmas).

## Goal: prove

```lean
theorem turnFieldStatic : TurnFieldStatic
```
with the fixed statement of `lean/Superexponential/AppendixFields.lean`:
```lean
def TurnFieldStatic : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 →
    Measurable (turnField a₁ a₂ ℓ ccw) ∧ (∀ z, ‖turnField a₁ a₂ ℓ ccw z‖ ≤ ℓ) ∧
      DivergenceFree (turnField a₁ a₂ ℓ ccw) ∧
      totalVariation (turnField a₁ a₂ ℓ ccw) ≤ ENNReal.ofReal (8 * ℓ ^ 2)
```

## The mathematics (write `y` for centered coordinates, `Q = (-ℓ/2, ℓ/2)²`)

In `Q`, `v = σ (0, 2y₁)` on `T_LR = {|y₂| < |y₁|}` and `v = σ (-2y₂, 0)` on `T_TB = {|y₁| ≤ |y₂|}`, with `σ = ±1`; `v = 0` off `Q`. Every integrand below is bounded and measurable, and vanishes off `Q`.

**Step 0 (reduction to `Q`).** For `f` periodic (`f (p + lattice k) = f p`) and integrable on the cell, `∫_{unitCell} f = ∫_{c + [-1/2,1/2)²} f` for any `c` (prove a translate lemma once, e.g. by splitting the cell, or via `project` being measure preserving from any translate of the cell to the torus). Take `c = (a₁ + ℓ/2, a₂ + ℓ/2)`; for `y ∈ [-1/2,1/2)²`, `centered (turnCenter a₁ a₂ ℓ) (project (c + y)) = y` (use `AddCircle.equivIco` lemmas such as `AddCircle.coe_equivIco_mk_apply`, `AddCircle.equivIco_coe_eq`, or `toIcoMod`). Then pass to `ℝ × ℝ` by a measure-preserving equivalence (`EuclideanSpace.volume_preserving_measurableEquiv`, `MeasureTheory.volume_preserving_finTwoArrow`, or copy `Shear.coords` / `coords_preserves` from `lean/Superexponential/Smoothing/ShearFlow.lean`, which you may import). Write `Φᵢⱼ(y) = (ψ i (c + y)) j` and `φ(c + y)`; partial derivatives `∂ⱼ` are `fderiv` applied to the basis vectors (`divergence (ψ i) p = ∂₁ψᵢ₁ + ∂₂ψᵢ₂` from `LinearMap.trace` on `Fin 2`; see `Smoothing/FlowDivergence.lean`, `trace_columns`, for a way to compute it).

**Step 1 (slices).** For `g` continuous on a closed interval with derivative `g'`, `∫_a^b g' = g b - g a`, and `∫_a^b 2t g'(t) dt = [2t g]_a^b - ∫_a^b 2g`. Use Fubini (`MeasureTheory.integral_prod`, `setIntegral_prod`) to write each integral over a triangle region as iterated integrals in the convenient order.

**Step 2 (divergence-free).** `∫ v · ∇φ = σ(E + F)` with
`E = -∫_{T_TB} 2y₂ ∂₁φ = -∫_{-ℓ/2}^{ℓ/2} 2y₂ [φ(|y₂|, y₂) - φ(-|y₂|, y₂)] dy₂` (horizontal slices, `y₁ ∈ (-|y₂|, |y₂|)`) and
`F = ∫_{T_LR} 2y₁ ∂₂φ = ∫_{-ℓ/2}^{ℓ/2} 2y₁ [φ(y₁, |y₁|) - φ(y₁, -|y₁|)] dy₁` (vertical slices).
Splitting `(-ℓ/2, ℓ/2)` at `0` and substituting `y ↦ -y` on the negative half, `E + F = ∫_0^{ℓ/2} (sum of the eight values) da = 0` (they cancel in pairs). (The boundary `|y₁| = |y₂|` has measure zero; you may place it in either region.)

**Step 3 (total variation).** For admissible `ψ` (`∑ᵢ ‖ψ i p‖² ≤ 1`, so each `|Φᵢⱼ| ≤ 1` and `|Φ₁₁| + |Φ₁₂| + |Φ₂₁| + |Φ₂₂| ≤ 2` by Cauchy–Schwarz), `∫ v · div ψ = σ (A + B + C + D)` with
- `A = ∫_{T_LR} 2y₁ ∂₁Φ₂₁` (horizontal slices `y₁ ∈ (|y₂|, ℓ/2)` and `(-ℓ/2, -|y₂|)`, by parts):
  `= ∫ [ℓ Φ₂₁(ℓ/2, y₂) + ℓ Φ₂₁(-ℓ/2, y₂) - 2|y₂| Φ₂₁(|y₂|, y₂) - 2|y₂| Φ₂₁(-|y₂|, y₂)] dy₂ - 2∫_{T_LR} Φ₂₁`,
- `B = ∫_{T_LR} 2y₁ ∂₂Φ₂₂ = ∫ 2y₁ [Φ₂₂(y₁, |y₁|) - Φ₂₂(y₁, -|y₁|)] dy₁`,
- `C = -∫_{T_TB} 2y₂ ∂₁Φ₁₁ = -∫ 2y₂ [Φ₁₁(|y₂|, y₂) - Φ₁₁(-|y₂|, y₂)] dy₂`,
- `D = -∫_{T_TB} 2y₂ ∂₂Φ₁₂` (vertical slices `y₂ ∈ (|y₁|, ℓ/2)` and `(-ℓ/2, -|y₁|)`, by parts):
  `= ∫ [-ℓ Φ₁₂(y₁, ℓ/2) - ℓ Φ₁₂(y₁, -ℓ/2) + 2|y₁| Φ₁₂(y₁, |y₁|) + 2|y₁| Φ₁₂(y₁, -|y₁|)] dy₁ + 2∫_{T_TB} Φ₁₂`.
Group the terms: (i) the four side terms `±ℓ Φ(±ℓ/2, ·)` integrate to at most `4ℓ²` in absolute value; (ii) `|-2Φ₂₁ 1_{T_LR} + 2Φ₁₂ 1_{T_TB}| ≤ 2` gives at most `2ℓ²`; (iii) the diagonal terms: after substituting `y ↦ ±a` with `a ∈ (0, ℓ/2)`, at the corner `(a, a)` they sum to `2a(-Φ₂₁ - Φ₁₁ + Φ₂₂ + Φ₁₂)(a, a)`, and similarly at the other three corners `(±a, ±a)`, each of absolute value at most `4a` (Cauchy–Schwarz), so in total at most `∫_0^{ℓ/2} 16a da = 2ℓ²`. **Do not bound the diagonal terms one by one** (that gives `10ℓ²`): combine the four terms at each corner before bounding. Total `8ℓ²`. Finally `totalVariation ≤ ofReal (8ℓ²)` by `iSup₂_le`/`iSup_le` and `ENNReal.ofReal_le_ofReal`.

Plan the Lean proof before coding: state the slice lemmas generally (for any continuous `g : ℝ × ℝ → ℝ` with continuous partial derivatives), prove them once, then instantiate. Measurability: `turnField` is built from `AddCircle.equivIco` (measurable via `AddCircle.measurableEquivIco`), `abs`, `max` and `if` on measurable sets. If the whole proof is too long, prove in order: measurability and bound, `DivergenceFree`, then the total variation, and report what is done.
