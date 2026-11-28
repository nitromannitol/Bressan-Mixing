import Bressan.TwoDirectionsStretchApproximation
import Bressan.TwoDirectionsStretchNumbers
import Bressan.TwoDirectionsArea
import Bressan.TwoDirectionsBasic
import Bressan.TwoDirectionsStretchAverages
import Bressan.TwoDirectionsStretchCharge
import Bressan.TwoDirectionsStretchStep
import Bressan.TwoDirectionsStretchTangent
import Bressan.TwoDirectionsStretchRatio
import Bressan.TwoDirectionsStretchGrid
import Bressan.TurnsStep1
import Bressan.TurnsTheoremMeasure

/-! # Stretch of pairs

Proposition 2 bounds the integral of the logarithm of the truncated distance ratio.
Counting complete portions on a dyadic time grid and averaging shear variation over
dyadic radii gives the same bound for the positive part of the logarithm. -/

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
  exact charged_gives_witness hε w hl hj hi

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
  exact count_completions ε hε w hl p

/-- In Step 4 of the proof of Proposition 2, the mass bound and Lemma 3 give the two
entries of the minimum at each dyadic level. -/
theorem level_charge_le (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {a j : ℕ} (hl : w.length = 2^a) (hj : j < a)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    ∑ i ∈ Finset.range (2^j), μ.real (charged ε w a j i) ≤
      min ((2:ℝ)^j) (3000 * totalVariation w ^ 2 / (2:ℝ)^j) := by
  exact level_charge_from_area harea w hj hslot hμ (fun i hi => charged_subset hε w hl hj hi)
    (fun i => referenceLabel_preserves w hw a j i)

/-- Summing the cell bounds over all levels costs at most $220σ$. -/
theorem sum_level_min_le (a : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ j ∈ Finset.range a, min ((2:ℝ)^j) (3000 * σ^2 / (2:ℝ)^j) ≤ 220 * σ := by
  exact sum_min_cells a hσ

/-- The mean number of portions, including the terminal portion, is at most $N_*$
in Step 5 of the proof of Proposition 2. -/
theorem integral_portionCount_le (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {a : ℕ} (hl : w.length = 2^a)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, portionCount ε w p ∂μ) ≤ μ.real univ + 2 * totalTurnCost w + 220 * totalVariation w := by
  exact integral_portionCount_from_levels hε w hw hl hμ
    (fun j hj => level_charge_le harea hε w hw hl hj hslot hμ)

/-- Up to the last slot of a portion one coordinate stays within $2r$.
Its final increment has modulus at most $ε$, so the ratio is bounded by $4+8Q$. -/
theorem portion_ratio_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (w : List StepMove)
    (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) {i : ℕ} (hi : i ≤ w.length) :
    let a := portionStart ε w p i
    let b := if i = w.length ∨ hit w p i then i else i+1
    startRadius ε w p b / startRadius ε w p a ≤ 4 + 8 * portionSum ε w p.1 a b := by
  exact portion_ratio_bound hε hε₁ w hslot p hi

/-- At each slot the transverse marginal is bounded by circle area. The integral of
each centered average over one period equals the variation per period. -/
theorem integral_portionSum_le {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, portionSum ε w p.1 0 w.length ∂μ) ≤ scaleCount ε * totalVariation w := by
  exact integral_portionSum_bound ε w hw hμ

/-- The tangent to the logarithm at $K=4+D$ bounds the sum on disjoint portions. -/
theorem stretch_le_tangent {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hslot : ∀ m ∈ w, m.variation ≤ ε) (p : Pair) :
    let K : ℝ := 4 + scaleCount ε
    positiveStretch ε (compose (w.map StepMove.toMove)) p ≤ turnStretch ε w p +
      portionCount ε w p * (Real.log K + 4/K - 1) + 8/K * portionSum ε w p.1 0 w.length := by
  exact tangent_stretch hε hε₁ w hslot p

/-- Steps 1–5 of the proof of Proposition 2 bound the integral of the positive part for step profiles. -/
theorem step_pairs_bound (harea : ShearAreaBound) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, positiveStretch ε (compose (w.map StepMove.toMove)) p ∂μ) ≤
      10 * totalTurnCost w + (μ.real univ + 220 * (totalTurnCost w + totalVariation w)) *
        Real.log (5 + 2 * Real.log (1/ε)) := by
  obtain ⟨a,v,hl,hv,hmap,hσ,hρ,hslot⟩ := exists_dyadic_refinement w hw hε
  haveI := finiteMeasure hμ
  let D : ℝ := scaleCount ε
  let K : ℝ := 4+D
  let C := Real.log K + 4/K - 1
  let σ := totalVariation v
  let ρ := totalTurnCost v
  let m := μ.real univ
  let N := m+2*ρ+220*σ
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hK : 4 ≤ K := le_add_of_nonneg_right hD
  have hK' : 0 < K := by linarith
  have hC : 0 ≤ C := log_coefficient_nonneg hK
  have hN : (∫ p, portionCount ε v p ∂μ) ≤ N := integral_portionCount_le harea hε hε₁ v hv hl
    (fun m hm => (hslot m hm).trans (min_le_right _ _)) hμ
  have hT := (turn_contributions v hv hε hε₁ hμ).2
  have hQ := integral_portionSum_le hε v hv hμ
  let φ := compose (v.map StepMove.toMove)
  have hI : Integrable (positiveStretch ε φ) μ := by
    refine Integrable.of_bound (measurable_stretch ε (measurePreserving_stepWord v hv).measurable).aestronglyMeasurable
      (Real.log (1/ε)) (ae_of_all μ (fun p => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (stretch_nonneg ..)]
    exact stretch_le_log hε hε₁ _ _
  have hiT := integrable_turnStretch (μ:=μ) hε hε₁ v hv
  have hiN := (integrable_portionCount_grid (μ:=μ) hε v hv hl).mul_const C
  have hiQ := (integrable_full_portionSum ε v hv hμ).const_mul (8/K)
  have havg := integral_mono hI ((hiT.add hiN).add hiQ) (fun p =>
    stretch_le_tangent hε hε₁ v (fun m hm => (hslot m hm).trans (min_le_left _ _)) p)
  rw [integral_add' (hiT.add hiN) hiQ, integral_add' hiT hiN, integral_mul_const,integral_const_mul] at havg
  have h₁ : (∫ p, positiveStretch ε φ p ∂μ) ≤ 10*ρ + N*C + 8/K*(D*σ) := havg.trans
    (add_le_add (add_le_add hT (mul_le_mul_of_nonneg_right hN hC)) (mul_le_mul_of_nonneg_left hQ (by positivity)))
  have hm : 0 ≤ m := measureReal_nonneg
  have hσ₀ : 0 ≤ σ := totalVariation_nonneg v
  have hρ₀ : 0 ≤ ρ := turnCost_nonneg _
  have h₂ : N*C + 8/K*(D*σ) ≤ N*Real.log K := absorb_portions hD hρ₀ hσ₀ hm rfl
  have hL : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).2 hε₁.le)
  have hKmax : K ≤ 5+2*Real.log (1/ε) := by
    have h := scaleCount_le hε hε₁
    change D ≤ _ at h; dsimp [K]; linarith
  have hNmax : N ≤ m+220*(ρ+σ) := by dsimp [N]; linarith
  rw [← hmap, ← hσ, ← hρ]
  calc _ ≤ 10*ρ + (N*C + 8/K*(D*σ)) := by simpa only [← add_assoc] using h₁
       _ ≤ 10*ρ + N*Real.log K := add_le_add le_rfl h₂
       _ ≤ _ := add_le_add le_rfl (mul_le_mul hNmax (Real.log_le_log hK' hKmax)
         (Real.log_nonneg (by linarith)) (by positivity))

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
  exact exists_approximate_word ms hms

end Bressan.TwoDirections.Stretch

namespace Bressan.TwoDirections

open Stretch

/-- In Step 6, dominated convergence extends the bound on the positive part of the logarithm
from periodic step profiles to BV profiles. -/
theorem pairs_bound_of_shear_area (harea : ShearAreaBound) : PairsBound := by
  intro ε hε hε₁ ms hms μ hμ
  haveI := finiteMeasure hμ
  obtain ⟨w, hw, hr, hσ, hc⟩ := exists_step_approximation ms hms
  let φ (n : ℕ) := compose ((w n).map StepMove.toMove)
  have hm (n : ℕ) : Measurable (φ n) := (measurePreserving_stepWord _ (hw n)).measurable
  have h₁ := ae_of_ae_map (μ := μ) measurable_fst.aemeasurable (ae_mono (marginals_fst_le hμ) hc)
  have h₂ := ae_of_ae_map (μ := μ) measurable_snd.aemeasurable (ae_mono (marginals_snd_le hμ) hc)
  have conv : ∀ᵐ p ∂μ, Tendsto (fun n => positiveStretch ε (φ n) p) atTop
      (𝓝 (positiveStretch ε (compose ms) p)) := by
    filter_upwards [h₁,h₂] with p h₁ h₂
    have hd := ((Turns.TheoremOne.continuous_truncDist ε).tendsto _).comp (h₁.prodMk_nhds h₂)
    have h' : 0 < Turns.truncDist ε (compose ms p.1) (compose ms p.2) / Turns.truncDist ε p.1 p.2 :=
      div_pos (lt_max_of_lt_right hε) (lt_max_of_lt_right hε)
    exact tendsto_const_nhds.max ((Real.continuousAt_log h'.ne').tendsto.comp
      (hd.div_const (Turns.truncDist ε p.1 p.2)))
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Pair => Real.log (1/ε))
    (fun n => (measurable_stretch ε (hm n)).aestronglyMeasurable) (integrable_const _) (fun n =>
      ae_of_all μ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (stretch_nonneg _ _ _)]
        exact stretch_le_log hε hε₁ _ _) conv
  apply le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hstep := step_pairs_bound harea hε hε₁ (w n) (hw n) hμ
  rw [hr n] at hstep
  refine hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hσ n)) (by norm_num))
  · exact Real.log_nonneg (by linarith [Real.log_nonneg ((one_le_div hε).2 hε₁.le)])

/-- The estimate in Proposition 2 holds for the positive part of the logarithm. -/
theorem pairs_bound : PairsBound := by
  exact pairs_bound_of_shear_area shear_area_bound

/-- Proposition 2, inequality (1), for the signed logarithm of the truncated distance ratio. -/
theorem pairs_bound_log (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (ms : List Move)
    (hms : ∀ m ∈ ms, m.Valid) (μ : Measure (Turns.TwoTorus × Turns.TwoTorus))
    (hμ : Turns.MarginalsLe μ) :
    (∫ p, Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) /
      Turns.truncDist ε p.1 p.2) ∂μ) ≤
      10 * turnCost ms + (μ.real univ + 220 * (turnCost ms + shearCost ms)) *
        Real.log (5 + 2 * Real.log (1 / ε)) := by
  haveI := finiteMeasure hμ
  let f (p : Turns.TwoTorus × Turns.TwoTorus) :=
    Real.log (Turns.truncDist ε (compose ms p.1) (compose ms p.2) / Turns.truncDist ε p.1 p.2)
  have hf : Integrable f μ := by
    refine Integrable.of_bound ?_ (Real.log (1 / ε)) (ae_of_all μ fun p => ?_)
    · exact ((Turns.TheoremOne.measurable_truncDist_comp ε (measurePreserving_compose hms).measurable).div
        (Turns.TheoremOne.measurable_truncDist_comp ε measurable_id)).log.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Turns.TheoremOne.abs_log_div_truncDist_le hε hε₁.le _ _ _ _
  have hpos : Integrable (fun p => max 0 (f p)) μ := by
    simpa only [max_comm] using hf.pos_part
  exact (integral_mono hf hpos (fun p => le_max_right 0 (f p))).trans (pairs_bound ε hε hε₁ ms hms μ hμ)

/-- Bounding the mass of the coupling by one gives a coarser estimate for the positive part. -/
theorem pairs_bound_coarse : PairsBoundCoarse := by
  intro ε hε hε₁ ms hms μ hμ
  apply (pairs_bound ε hε hε₁ ms hms μ hμ).trans
  set L := Real.log (1/ε)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 hε₁.le)
  have hm := pair_mass_le_one hμ
  have h₅ : Real.log 5 ≤ 7/4 := by
    rw [show (5:ℝ) = (2^2)*(5/4) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  have hlog : Real.log (5+2*L) ≤ 7/4 + Real.log (1+L) := calc
    _ ≤ Real.log (5*(1+L)) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := by rw [Real.log_mul (by norm_num) (by positivity)]; linarith
  have hA : 0 ≤ cost ms := add_nonneg (turnCost_nonneg _) (shearCost_nonneg _)
  have hT : turnCost ms ≤ cost ms := le_add_of_nonneg_right (shearCost_nonneg ms)
  have hlog' := Real.log_nonneg (by linarith : 1 ≤ 1+L)
  have hlog₀ := Real.log_nonneg (by linarith : 1 ≤ 5+2*L)
  have h := mul_le_mul (add_le_add hm (le_refl (220*cost ms))) hlog hlog₀ (by positivity : 0 ≤ 1+220*cost ms)
  nlinarith [mul_nonneg hA hlog']

end Bressan.TwoDirections
