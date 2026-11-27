import Bressan.TwoDirectionsDyadic
import Bressan.TwoDirectionsStretchPortions
import Bressan.TwoDirectionsStretchNumbers

/-! # Expected number of completed intervals

At a fixed level each dyadic cell has shear variation at most $2σ/2^j$.
The area estimate for that cell bounds its charged mass by the product of
its two directional variations. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

theorem count_completions_from_intervals {ε : ℝ} {w : List StepMove} {a : ℕ}
    (hl : w.length = 2^a) (p : Pair)
    (hlen : ∀ n ∈ completions ε w p, portionStart ε w p n < n)
    (hsep : ∀ n ∈ completions ε w p, ∀ m ∈ completions ε w p,
      n < m → n+1 ≤ portionStart ε w p m) :
    ((completions ε w p).card : ℝ) = ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j),
      (charged ε w a j i).indicator (fun _ => (1:ℝ)) p := by
  have hright (n : ℕ) (hn : n ∈ completions ε w p) : n < 2^a :=
    hl ▸ Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  simpa only [Set.indicator_apply, charged, mem_setOf_eq] using
    card_eq_sum_charged_cells hlen hright hsep

theorem count_completions (ε : ℝ) (hε : 0 < ε) (w : List StepMove) {a : ℕ}
    (hl : w.length = 2^a) (p : Pair) :
    ((completions ε w p).card : ℝ) = ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j),
      (charged ε w a j i).indicator (fun _ => (1:ℝ)) p := by
  apply count_completions_from_intervals hl p
  · intro n hn
    have h := completed_length hε (Finset.mem_filter.mp hn).2
    omega
  · intro n hn m _ hnm
    have hr := completion_reset (Finset.mem_filter.mp hn).2
    rw [← hr]
    exact portionStart_mono ε w p (by omega)

private theorem variation_shearSublist (l : List StepMove) :
    verticalVariation (l.filterMap StepMove.shear?) + horizontalVariation (l.filterMap StepMove.shear?) =
      totalVariation l := by
  induction l with
  | nil => simp [verticalVariation, horizontalVariation, totalVariation]
  | cons m ms ih =>
    cases m with
    | turn => simpa [totalVariation, StepMove.shear?, StepMove.variation] using ih
    | idle => simpa [totalVariation, StepMove.shear?, StepMove.variation] using ih
    | shear s =>
      cases s <;> simp only [List.filterMap_cons, StepMove.shear?, totalVariation, StepMove.variation,
        List.map_cons, List.sum_cons, verticalVariation, horizontalVariation] at * <;> linarith

private theorem totalVariation_le {l : List StepMove} {t : ℝ} (h : ∀ m ∈ l, m.variation ≤ t) :
    totalVariation l ≤ l.length * t := by
  induction l with
  | nil => simp [totalVariation]
  | cons m ms ih =>
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hhead := h m List.mem_cons_self
    simp only [totalVariation, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    linarith

private theorem cell_totalVariation_le {w : List StepMove} {a j : ℕ} (i : ℕ) (hj : j < a)
    (hσ : 0 ≤ totalVariation w)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a) :
    let sw := shearSubword w (cellLeft a j i) (cellRight a j i)
    verticalVariation sw + horizontalVariation sw ≤ 2 * (totalVariation w / (2:ℝ)^j) := by
  let b := cellLeft a j i
  let c := cellRight a j i
  let l := (w.drop b).take (c-b)
  change verticalVariation (l.filterMap StepMove.shear?) + horizontalVariation (l.filterMap StepMove.shear?) ≤ _
  rw [variation_shearSublist]
  have mem (m) (hm : m ∈ l) := hslot m (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have width : c-b = 2^(a-j) := by simp [c,b,cellRight,cellLeft,Nat.add_mul]
  have length : (l.length : ℝ) ≤ (2:ℝ)^(a-j) := by
    have t : l.length ≤ 2^(a-j) := by rw [← width]; exact List.length_take_le _ _
    exact_mod_cast t
  have pow_split : (2:ℝ)^a = 2^(a-j) * 2^j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  calc totalVariation l ≤ (l.length : ℝ) * _ := totalVariation_le mem
    _ ≤ (2:ℝ)^(a-j) * (2 * totalVariation w / (2:ℝ)^a) :=
      mul_le_mul_of_nonneg_right length (by positivity)
    _ = _ := by rw [pow_split]; field_simp

private theorem variations_nonneg (l : List StepShear) :
    0 ≤ verticalVariation l ∧ 0 ≤ horizontalVariation l := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons s l ih =>
    cases s with
    | vertical f => exact ⟨add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) ih.1, ih.2⟩
    | horizontal f => exact ⟨ih.1, add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) ih.2⟩

/-- Step 4 of the proof of Proposition 2 bounds the mass at one dyadic level
by applying Lemma 3 at the midpoint of each block. -/
theorem level_charge_from_area (harea : ShearAreaBound) {ε : ℝ} (w : List StepMove)
    {a j : ℕ} (hj : j < a)
    (hslot : ∀ m ∈ w, m.variation ≤ 2 * totalVariation w / (2:ℝ)^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ)
    (hcharged : ∀ i < 2^j, charged ε w a j i ⊆
      (fun p : Pair => referenceLabel w a j i p.1) ⁻¹'
        shearWitnessSet (shearSubword w (cellLeft a j i) (cellRight a j i)) 2)
    (hlabel : ∀ i, MeasurePreserving (referenceLabel w a j i) volume volume) :
    ∑ i ∈ Finset.range (2^j), μ.real (charged ε w a j i) ≤
      min ((2:ℝ)^j) (3000 * totalVariation w ^ 2 / (2:ℝ)^j) := by
  letI := finiteMeasure hμ
  have hσ : 0 ≤ totalVariation w := by
    rw [← variation_shearSublist]
    exact add_nonneg (variations_nonneg _).1 (variations_nonneg _).2
  have hcell (i) (hi : i < 2^j) :
      μ.real (charged ε w a j i) ≤ 3000 * (totalVariation w / (2:ℝ)^j)^2 := by
    let sw := shearSubword w (cellLeft a j i) (cellRight a j i)
    have ha := harea sw 2 (by norm_num)
    have meas := (hlabel i).measurable ha.1
    have hs : charged ε w a j i ⊆ (referenceLabel w a j i ⁻¹' shearWitnessSet sw 2) ×ˢ univ :=
      fun p hp => ⟨hcharged i hi hp, trivial⟩
    have hm := (hμ _ meas).1
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hm
    change μ.real (_ ×ˢ univ) ≤ volume.real _ at h1
    rw [measureReal_def (μ := volume), (hlabel i).measure_preimage ha.1.nullMeasurableSet] at h1
    have sum := cell_totalVariation_le i hj hσ hslot
    have hsq := pow_le_pow_left₀ (add_nonneg (variations_nonneg sw).1 (variations_nonneg sw).2) sum 2
    change (verticalVariation sw + horizontalVariation sw)^2 ≤ _ at hsq
    apply ((measureReal_mono hs).trans h1).trans
    apply ha.2.2.trans
    nlinarith [sq_nonneg (verticalVariation sw - horizontalVariation sw),
      sq_nonneg (totalVariation w / (2:ℝ)^j)]
  apply le_min
  · calc _ ≤ ∑ _i ∈ Finset.range (2^j), (1:ℝ) :=
          Finset.sum_le_sum fun _ _ => (measureReal_mono (subset_univ _)).trans (pair_mass_le_one hμ)
      _ = _ := by simp
  · calc _ ≤ ∑ _i ∈ Finset.range (2^j), 3000 * (totalVariation w / (2:ℝ)^j)^2 :=
          Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi)
      _ = _ := by simp; field_simp

/-- Integrate the finite count and sum the estimates at the dyadic levels. -/
theorem integral_portionCount_from_levels {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {a : ℕ} (hl : w.length = 2^a)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ)
    (hlevels : ∀ j < a, ∑ i ∈ Finset.range (2^j), μ.real (charged ε w a j i) ≤
      min ((2:ℝ)^j) (3000 * totalVariation w ^ 2 / (2:ℝ)^j)) :
    (∫ p, portionCount ε w p ∂μ) ≤ μ.real univ + 2 * totalTurnCost w + 220 * totalVariation w := by
  letI := finiteMeasure hμ
  let f (j i : ℕ) := (charged ε w a j i).indicator (fun _ => (1:ℝ))
  have hf (j i) : Integrable (f j i) μ := (integrable_const (1:ℝ)).indicator
    (measurableSet_charged ε w hw a j i)
  have hi (j) : Integrable (fun p => ∑ i ∈ Finset.range (2^j), f j i p) μ :=
    integrable_finsetSum _ fun i _ => hf j i
  have hhit : Integrable (hitCount w) μ := by
    have eq := funext (hitCount_eq w)
    rw [eq]
    exact integrable_finsetSum _ fun i _ => (integrable_const (1:ℝ)).indicator (measurableSet_hit w hw i)
  have hσ : 0 ≤ totalVariation w := by
    rw [← variation_shearSublist]
    exact add_nonneg (variations_nonneg _).1 (variations_nonneg _).2
  have he (p) : portionCount ε w p = (1 + hitCount w p) +
      ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j), f j i p := by
    rw [portionCount, count_completions ε hε w hl]
  have leftInt : Integrable (fun p => (1:ℝ) + hitCount w p) μ := (integrable_const _).add hhit
  have rightInt : Integrable (fun p => ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range (2^j), f j i p) μ :=
    integrable_finsetSum _ fun j _ => hi j
  simp_rw [he]
  rw [integral_add leftInt rightInt, integral_add (integrable_const (1:ℝ)) hhit, integral_const, smul_eq_mul, mul_one,
    integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_finsetSum _ (fun i _ => hf _ i), f,
    integral_indicator_const _ (measurableSet_charged ε w hw _ _ _), smul_eq_mul, mul_one]
  exact add_le_add (add_le_add le_rfl (integral_hitCount_le w hw hμ))
    ((Finset.sum_le_sum (fun j hj => hlevels j (Finset.mem_range.mp hj))).trans
      (sum_min_cells _ hσ))

end Bressan.TwoDirections.Stretch
