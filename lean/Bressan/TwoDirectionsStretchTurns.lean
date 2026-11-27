import Bressan.TwoDirectionsStretchMeasure


/-! # The number of hit turns and their logarithmic stretch -/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace Bressan.TwoDirections.Stretch

theorem valid_getD (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ) :
    (w.getD i .idle).Valid := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; trivial

theorem measurableSet_region (m : StepMove) : MeasurableSet m.region := by
  cases m with
  | turn a b u v k => exact (Turns.PairsWeak.isOpen_rect _ _ _ _).measurableSet
  | shear | idle => exact MeasurableSet.empty

theorem measurableSet_hit (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ) :
    MeasurableSet {p | hit w p i} := by
  have ht := (measurePreserving_traj w hw i).measurable
  exact ((ht.comp measurable_fst) (measurableSet_region _)).union
    ((ht.comp measurable_snd) (measurableSet_region _))

theorem measureReal_region_le {m : StepMove} (hm : m.Valid) : volume.real m.region ≤ m.toMove.turnCost := by
  cases m with
  | turn a b u v k =>
    have := Turns.PairsWeak.volume_region_le (m := .turn a b u v k) hm
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this
  | shear s => cases s <;> simp [StepMove.region, StepMove.toMove, Move.turnCost, Turns.Move.turnCost]
  | idle => simp [StepMove.region, StepMove.toMove, Move.turnCost, Turns.Move.turnCost]

theorem sum_getD (w : List StepMove) (f : StepMove → ℝ) :
    ∑ i ∈ Finset.range w.length, f (w.getD i .idle) = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons m w ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, add_comm]

theorem measureReal_hit_le (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) (i : ℕ) :
    μ.real {p | hit w p i} ≤ 2*(w.getD i .idle).toMove.turnCost := by
  let F := trajectory w i ⁻¹' (w.getD i .idle).region
  have ht := measurePreserving_traj w hw i
  have hF : MeasurableSet F := ht.measurable (measurableSet_region _)
  have hcost : volume.real F ≤ (w.getD i .idle).toMove.turnCost := by
    rw [measureReal_def, ht.measure_preimage (measurableSet_region _).nullMeasurableSet]
    exact measureReal_region_le (valid_getD w hw i)
  have hmass₁ := ENNReal.toReal_mono (measure_ne_top _ _) (hμ F hF).1
  have hmass₂ := ENNReal.toReal_mono (measure_ne_top _ _) (hμ F hF).2
  change μ.real (F ×ˢ univ) ≤ volume.real F at hmass₁
  change μ.real (univ ×ˢ F) ≤ volume.real F at hmass₂
  haveI := finiteMeasure hμ
  have hu : {p | hit w p i} = F ×ˢ univ ∪ univ ×ˢ F := by
    ext p
    simp [hit,F]
  rw [hu]
  linarith [measureReal_union_le (μ := μ) (F ×ˢ univ) (univ ×ˢ F)]

theorem hitCount_eq (w : List StepMove) (p : Pair) :
    hitCount w p = ∑ i ∈ Finset.range w.length,
      {p | hit w p i}.indicator (fun _ => (1:ℝ)) p := by
  rw [hitCount, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : hit w p i <;> simp [h, Set.indicator]

theorem integral_hitCount_le (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, hitCount w p ∂μ) ≤ 2*totalTurnCost w := by
  haveI := finiteMeasure hμ
  simp_rw [hitCount_eq]
  rw [integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (measurableSet_hit w hw i))]
  simp_rw [integral_indicator_const _ (measurableSet_hit w hw _), smul_eq_mul, mul_one]
  calc
    _ ≤ ∑ i ∈ Finset.range w.length, 2*(w.getD i .idle).toMove.turnCost :=
      Finset.sum_le_sum fun i _ => measureReal_hit_le w hw hμ i
    _ = _ := by rw [← Finset.mul_sum, sum_getD w (fun m => m.toMove.turnCost)]
                simp [totalTurnCost,turnCost,Function.comp_def]

private def hitLog (ε : ℝ) (w : List StepMove) (i : ℕ) (p : Pair) : ℝ :=
  if hit w p i then positiveStretch ε (w.getD i .idle).toMove.map (trajectory w i p.1, trajectory w i p.2) else 0

private theorem measurable_pref (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ) :
    Measurable (fun p : Pair => (trajectory w i p.1, trajectory w i p.2)) := by
  have ht := (measurePreserving_traj w hw i).measurable
  exact (ht.comp measurable_fst).prodMk (ht.comp measurable_snd)

private theorem integrable_pref_stretch {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ)
    {μ : Measure Pair} [IsFiniteMeasure μ] :
    Integrable (fun p : Pair =>
      positiveStretch ε (w.getD i .idle).toMove.map (trajectory w i p.1, trajectory w i p.2)) μ := by
  apply Integrable.of_bound ((measurable_stretch ε (measurePreserving_step (valid_getD w hw i)).measurable).comp
    (measurable_pref w hw i)).aestronglyMeasurable (Real.log (1/ε))
  apply Filter.Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (stretch_nonneg _ _ _)]
  exact stretch_le_log hε hε₁ _ _

private theorem integrable_hitLog {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (i : ℕ) {μ : Measure Pair} [IsFiniteMeasure μ] :
    Integrable (hitLog ε w i) μ :=
  (integrable_pref_stretch hε hε₁ w hw i).indicator (measurableSet_hit w hw i)

theorem integrable_turnStretch {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} [IsFiniteMeasure μ] :
    Integrable (turnStretch ε w) μ :=
  integrable_finsetSum _ fun i _ => integrable_hitLog hε hε₁ w hw i

theorem integral_turnStretch_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, turnStretch ε w p ∂μ) ≤ 10*totalTurnCost w := by
  haveI := finiteMeasure hμ
  change (∫ p, ∑ i ∈ Finset.range w.length, hitLog ε w i p ∂μ) ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_hitLog hε hε₁ w hw i)]
  calc
    _ ≤ ∑ i ∈ Finset.range w.length, 10 * (w.getD i .idle).toMove.turnCost := by
      apply Finset.sum_le_sum
      intro i _
      by_cases he : (w.getD i .idle).region = ∅
      · have h : ∀ p, ¬ hit w p i := by intro p; simp only [hit, he, notMem_empty, or_self, not_false_eq_true]
        simp only [hitLog, if_neg (h _), integral_zero]
        cases hm : w.getD i .idle with
        | turn => exact mul_nonneg (by norm_num) (sq_nonneg _)
        | shear s => cases s <;> simp [StepMove.toMove,Move.turnCost,Turns.Move.turnCost]
        | idle => simp [StepMove.toMove,Move.turnCost,Turns.Move.turnCost]
      · let F (p : Pair) := (trajectory w i p.1, trajectory w i p.2)
        have hmode : ∃ a b u v k, w.getD i .idle = .turn a b u v k := by
          cases hm : w.getD i .idle with
          | turn => exact ⟨_,_,_,_,_,rfl⟩
          | shear | idle => rw [hm] at he; exact (he rfl).elim
        obtain ⟨a,b,u,v,k,hm⟩ := hmode
        have hle : ∀ p, hitLog ε w i p ≤ positiveStretch ε (w.getD i .idle).toMove.map (F p) := by
          intro p
          unfold hitLog
          split_ifs
          · exact le_rfl
          · exact stretch_nonneg _ _ _
        refine (integral_mono (integrable_hitLog hε hε₁ w hw i)
          (integrable_pref_stretch hε hε₁ w hw i) hle).trans ?_
        rw [show (∫ p, positiveStretch ε (w.getD i .idle).toMove.map (F p) ∂μ) =
          ∫ p, positiveStretch ε (w.getD i .idle).toMove.map p ∂(μ.map F) by
          rw [integral_map (measurable_pref w hw i).aemeasurable
            (measurable_stretch ε (measurePreserving_step (valid_getD w hw i)).measurable).aestronglyMeasurable]]
        have hmvalid := valid_getD w hw i
        rw [hm] at hmvalid ⊢
        exact integral_turn_positive hε hmvalid (marginals_map hμ (measurePreserving_traj w hw i))
    _ = _ := by rw [← Finset.mul_sum, sum_getD w (fun m => m.toMove.turnCost)]
                simp [totalTurnCost,turnCost,Function.comp_def]

end Bressan.TwoDirections.Stretch
