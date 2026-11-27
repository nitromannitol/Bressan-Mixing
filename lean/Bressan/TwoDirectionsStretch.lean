import Bressan.TwoDirectionsStretchSampling
import Bressan.TwoDirectionsStretchNumbers
import Bressan.TwoDirectionsStretchTurns
import Bressan.TwoDirectionsStretchGrid
import Bressan.TurnsStep1
import Bressan.TurnsTheoremMeasure

/-! # Stretch of pairs

Proposition 3 uses the positive part of the logarithm. The proof counts completed
intervals on a dyadic time grid and averages the variation over dyadic spatial radii. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace Bressan.TwoDirections.Stretch

/-- Splitting each step shear into equal displacements and padding with idle slots
gives a dyadic time grid. Each slot spends at most $2σ/2^a$ variation and at most $ε$. -/
theorem exists_dyadic_refinement (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℕ) (v : List StepMove), v.length = 2^a ∧ (∀ m ∈ v, m.Valid) ∧
      compose (v.map StepMove.toMove) = compose (w.map StepMove.toMove) ∧
      totalVariation v = totalVariation w ∧ totalTurnCost v = totalTurnCost w ∧
      ∀ m ∈ v, m.variation ≤ min ε (2 * totalVariation v / (2:ℝ)^a) := by
  exact grid_refinement w hw hε

/-- The integrated number of hit turns and their integrated positive logarithmic stretch. -/
theorem turn_contributions (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, hitCount w p ∂μ) ≤ 2 * totalTurnCost w ∧
    (∫ p, turnStretch ε w p ∂μ) ≤ 10 * totalTurnCost w := by
  exact ⟨integral_hitCount_le w hw hμ, integral_turnStretch_le hε hε₁ w hw hμ⟩

/-- On a completed interval both coordinate maxima are controlled by the variation
in the two bands about the reference trajectory of its dyadic cell. -/
theorem charged_subset {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    {a j i : ℕ} (hl : w.length = 2^a) (hj : j < a) (hi : i < 2^j) :
    charged ε w a j i ⊆ (fun p : Pair => referenceLabel w a j i p.1) ⁻¹'
      shearWitnessSet (shearSubword w (cellLeft a j i) (cellRight a j i)) 2 := by
  sorry

/-- Pulling the point at the midpoint back along the shear subword preserves area. -/
theorem measurePreserving_referenceLabel (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    (a j i : ℕ) : MeasurePreserving (referenceLabel w a j i) volume volume := by
  exact referenceLabel_preserves w hw a j i

/-- Distinct completions for a pair have disjoint interiors. Each has exactly one
smallest containing dyadic cell, whose midpoint lies in its interior. -/
theorem count_completions_eq_sum {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    {a : ℕ} (hl : w.length = 2^a) (p : Pair) :
    ((completions ε w p).card : ℝ) =
      ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j),
        (charged ε w a j i).indicator (fun _ => (1:ℝ)) p := by
  sorry

/-- At each level the trivial bound and Lemma 2 give the two entries of the minimum. -/
theorem level_charge_le (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {a j : ℕ} (hl : w.length = 2^a) (hj : j < a)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    ∑ i ∈ Finset.range (2^j), μ.real (charged ε w a j i) ≤
      min ((2:ℝ)^j) (3000 * totalVariation w ^ 2 / (2:ℝ)^j) := by
  sorry

/-- Summing the cell bounds over all levels costs at most $220σ$. -/
theorem sum_level_min_le (a : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (3000 * σ^2 / (2:ℝ)^j) ≤ 220 * σ := by
  exact sum_min_cells a hσ

/-- Inequality (15) on the finite grid, including the terminal portion. -/
theorem integral_portionCount_le (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {a : ℕ} (hl : w.length = 2^a)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, portionCount ε w p ∂μ) ≤ μ.real univ + 2 * totalTurnCost w + 220 * totalVariation w := by
  sorry

/-- Up to the last slot of a portion one coordinate stays within $2r$.
Its final increment has modulus at most $ε$, so the ratio is bounded by $4+8Q$. -/
theorem portion_ratio_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (w : List StepMove)
    (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) {i : ℕ} (hi : i ≤ w.length) :
    let a := portionStart ε w p i
    let b := if i = w.length ∨ hit w p i then i else i+1
    startRadius ε w p b / startRadius ε w p a ≤ 4 + 8 * portionSum ε w p.1 a b := by
  sorry

/-- At each slot the transverse marginal is bounded by circle area. The integral of
each centered average over one period equals the variation per period. -/
theorem integral_portionSum_le {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, portionSum ε w p.1 0 w.length ∂μ) ≤ scaleCount ε * totalVariation w := by
  sorry

/-- The tangent to the logarithm at $K=4+D$ bounds the sum on disjoint portions. -/
theorem stretch_le_tangent {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) :
    let K : ℝ := 4 + scaleCount ε
    positiveStretch ε (compose (w.map StepMove.toMove)) p ≤ turnStretch ε w p +
      portionCount ε w p * (Real.log K + 4/K - 1) + 8/K * portionSum ε w p.1 0 w.length := by
  sorry

/-- Proposition 3 for step profiles. -/
theorem step_pairs_bound (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, positiveStretch ε (compose (w.map StepMove.toMove)) p ∂μ) ≤
      10 * totalTurnCost w + (μ.real univ + 220 * (totalTurnCost w + totalVariation w)) *
        Real.log (5 + 2 * Real.log (1/ε)) := by
  sorry

/-- Sampling on a periodic grid gives a step profile of no greater variation.
The sample at $x$ is taken at the grid point just to its left. -/
theorem exists_sampled_profile {g : ℝ → ℝ} (hg : (Turns.Move.shear g).Valid) (n : ℕ) :
    ∃ f : StepProfile, f.variation ≤ (Turns.Move.shear g).shearCost ∧
      ∀ x : ℝ, f.value x = g (⌊(n+1:ℝ) * x⌋ / (n+1:ℝ)) := by
  exact exists_grid_profile hg n

/-- All tested transverse coordinates avoid the discontinuities of their BV profiles
almost everywhere. Sampled words converge at these starts. -/
theorem exists_step_approximation (ms : List Move) (hms : ∀ m ∈ ms, m.Valid) :
    ∃ w : ℕ → List StepMove, (∀ n, ∀ m ∈ w n, m.Valid) ∧
      (∀ n, totalTurnCost (w n) = turnCost ms) ∧ (∀ n, totalVariation (w n) ≤ shearCost ms) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => compose ((w n).map StepMove.toMove) z) atTop
        (𝓝 (compose ms z)) := by
  sorry

end Bressan.TwoDirections.Stretch

namespace Bressan.TwoDirections

/-- Dominated convergence carries (12) from periodic step profiles to BV profiles. -/
theorem pairs_bound_of_shear_area (harea : ShearAreaBound) : PairsBound := by
  sorry

/-- Proposition 3 of *Mixing by turns and shears in two directions*. -/
theorem pairs_bound : PairsBound := by
  sorry

/-- The coarser bound following (12), using that the mass of the coupling is at most one. -/
theorem pairs_bound_coarse {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (ms : List Move)
    (hms : ∀ m ∈ ms, m.Valid) {μ : Measure (Turns.TwoTorus × Turns.TwoTorus)}
    (hμ : Turns.MarginalsLe μ) :
    (∫ p, max 0 (Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) /
      Turns.truncDist ε p.1 p.2)) ∂μ) ≤
      400 * (1 + cost ms) * (1 + Real.log (1 + Real.log (1/ε))) := by
  sorry

end Bressan.TwoDirections
