# Task B-w3: the chord estimate and injectivity of the moves (then: Lemma A.1 for shifts)

You are a Lean 4 worker. Read `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/common.md` first and follow it. Your report: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/w3-report.md`.

## Context

The paper `~/bressan-lean-B/paper/bressan.tex` ends (proof of Theorem 1.2, last paragraph) with the chord estimate: on each vertical line, `1_{A_h} - 1/2` is the derivative of a periodic function with values in `[0, h/4]`, so for a ball `B` of radius `ε`, `|∫_B (1_{A_h} - 1/2)| ≤ ε h / 2`. Read `lean/Superexponential/Statement.lean` (`stripes`, `Move`, `Move.map`, `compose`, `IncompressibleFlow`, `finalColor`, `deviation`, `halfBand`, `lattice`, `unitCell`), `lean/Superexponential/Torus.lean` (`project`) and `lean/Superexponential/Steps.lean`.

The directory `lean/Superexponential/Smoothing/` is a copy (namespace `Superexponential.Smoothing`) of files of an older formalization. Useful there:
- `Smoothing/ChordDisk.lean`: `Chord.ideal_disk_discrepancy`: `|vol(ball p r ∩ stripeSet h) - vol(ball p r)/2| ≤ h r / 2` in the plane, for every `r > 0` (`stripeSet` in `Smoothing/StripeDisks.lean`).
- `Smoothing/ChordMixing.lean`: `quotientStripes`, `project_quotientStripes` (`project ⁻¹' quotientStripes (1/M) = stripeSet (1/M)`), `plane_ball_area`, and `uniform_disk_density`, which is the estimate you need but only for `r ≤ 1/2` (it lifts the disk to the torus with `lift_disk_measure`).
- `Smoothing/TorusArea.lean`: `cell_volume` (`vol(project ⁻¹' T ∩ unitCell) = vol T`), `project_preserving`, `project_measurable`, `halfBand_stripes_null`, `lowerStripes_eq`, `stripes_ae_eq`.
- `Smoothing/RepairFlowColor.lean`: `finalColor_eq_project_ae`, `quotientHalfBand`.
- `Smoothing/Periodization.lean`: `lattice_of_project_eq` and friends.
The `project` of the Smoothing files (`Smoothing.Repair.project`, `Smoothing.ShortPaper.project`) are definitionally equal to `Superexponential.project` up to unfolding; bridge with `rfl`/`show`.

## Your files

`lean/Superexponential/Chord.lean`, `lean/Superexponential/ComposeInjective.lean`, and if needed more files `lean/Superexponential/Chord*.lean`.

## Phase 1 (main goal): prove

```lean
theorem chordEstimate : ChordEstimate          -- in Chord.lean
theorem composeInjective : ComposeInjective    -- in ComposeInjective.lean
```
with the fixed statements of `lean/Superexponential/Steps.lean`:
```lean
def ComposeInjective : Prop :=
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → Function.Injective (compose ms)

def ChordEstimate : Prop :=
  ∀ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (F : TwoTorus → TwoTorus)
    (G : Set TwoTorus) (N : ℕ) (r η : ℝ),
    MeasurePreserving Φ volume volume → (∀ p, project (X.trajectory 1 p) = Φ (project p)) →
    volume.real G ≤ η → (∀ z ∉ G, Φ z = F z) → Function.Injective F →
    volume ((F '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0 → 0 < N → 0 < r → r ≤ 1 →
    ∀ p : Plane, deviation X r p ≤ 1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2)
```
Suggested route for `ChordEstimate`.
1. `finalColor X = project ⁻¹' (Φ '' S')` with `S' = project '' halfBand`: if `project q = Φ (project p₀)` with `p₀ ∈ halfBand`, then `project (X.trajectory 1 p₀) = project q`, so `q = X.trajectory 1 p₀ + lattice k` for some `k` (copy or adapt `Periodization.lattice_of_project_eq`), and `q = X.trajectory 1 (p₀ + lattice k)` by `X.equivariant`, with `p₀ + lattice k ∈ halfBand`.
2. `S'` is measurable and `volume (S' ∆ stripes 1) = 0` (they differ by the circle `y = 0`).
3. With `E = Φ '' S'`: `E ∆ (F '' stripes 1) ⊆ Φ '' (S' ∆ stripes 1) ∪ Φ '' G` (use `F` injective and `Φ = F` off `G`), and `volume (Φ '' A) = volume A` for every `A` (`Φ '' A = Φ.symm ⁻¹' A`, and `Φ.symm` preserves measure; `MeasurePreserving.symm`, `MeasurePreserving.measure_preimage_equiv`). Hence `volume.real (E ∆ stripes (1/N)) ≤ η`.
4. For `r ≤ 1` the ball `B = ball p r` lies in four translates of the unit cell, `[p₀-1, p₀+1) × [p₁-1, p₁+1)`; the part in a translate `q + [0,1)²` of a periodic set `project ⁻¹' T` has area `vol T` (prove the translate version of `cell_volume`, e.g. from `cell_volume` and `measurePreserving_add_right`, or directly with the product structure). So `|vol(B ∩ project⁻¹' E) - vol(B ∩ project⁻¹' stripes(1/N))| ≤ 4 η`.
5. `project ⁻¹' stripes (1/N)` agrees with `stripeSet (1/N)` (compare with `quotientStripes`; `stripes h` uses `Int.fract (y/h) < 1/2` with `y ∈ [0,1)`), and `Chord.ideal_disk_discrepancy` with `plane_ball_area` (`vol B = π r²`) gives the main term `h r / 2`. Divide by `π r²`.

Suggested route for `ComposeInjective`: each `Move.map` of a valid move is injective. A shift moves only the second coordinate and preserves membership in the column. A turn maps the square `square a₁ a₂ ℓ` into itself (for `z = (↑x, ↑y)` with `x, y` in the open intervals, the image is `(↑(c₁ - (y - c₂)), ↑(c₂ + (x - c₁)))` with `c = (a₁ + ℓ/2, a₂ + ℓ/2)`, again of this form), is injective there (it is an affine bijection of the torus) and fixes the other points. Then induct on the list (`compose (m :: ms) = compose ms ∘ m.map`).

## Phase 2 (after Phase 1 is complete and reported): Lemma A.1 for shifts

Then prove, in new files `lean/Superexponential/ShiftField*.lean`,
```lean
theorem shiftFieldStatic : ShiftFieldStatic
theorem shiftFieldFlow : ShiftFieldFlow
```
(fixed statements in `lean/Superexponential/AppendixFields.lean`; read `lean/Superexponential/Appendix.lean` for `DivergenceFree`, `totalVariation`, `IsRegularLagrangianFlow`). Write to your report when you start Phase 2.
- `shiftField α β s` is `(0, s)` on the column and `0` off it; it depends only on the first coordinate.
- Divergence-free: `∫_{cell} s 1_{col}(x₁) ∂₂φ = 0` by Fubini (`Plane ≃ ℝ × ℝ`, e.g. `Smoothing.Shear.coords` with `coords_preserves`, see `Smoothing/ShearFlow.lean`) and `∫₀¹ ∂₂φ(x₁, x₂) dx₂ = 0` for periodic `φ`.
- `totalVariation ≤ 2|s|`: for each admissible `ψ`, `∫ v · div ψ = s ∫ 1_{col}(x₁) (∂₁ψ₂₁ + ∂₂ψ₂₂)`; the second term vanishes as above; integrate the first over the translated cell `[α, α + 1) × [0, 1)` (integrals of periodic functions over any translate of the cell agree), so that the column is `[α, β]` there and `∫_α^β ∂₁ψ₂₁ dx₁ = ψ₂₁(β, x₂) - ψ₂₁(α, x₂)`, of absolute value at most 2. Then use `iSup₂_le`-style lemmas for the supremum in `ℝ≥0∞`.
- Flow: `X t x = x + t • shiftField α β s (project x)`. It moves only the second coordinate, so `shiftField (project (X τ x)) = shiftField (project x)` and the integral equation is immediate; `X t` preserves Lebesgue measure (a measurable shear: by Fubini, translation in the second variable by an amount depending on the first), so `regular` holds with `A h = univ`, `C h = 1`; and `project (X 1 x) = (Move.shift α β s).map (project x)` for every `x`.
