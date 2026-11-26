import Bressan.TurnsStep1
import Bressan.TurnsPairsBlocks
import Bressan.TurnsPairsWeak

/-! # Lemma 4 of the paper *Mixing by turns and shears*

For every composition of turns and vertical shears and every measure on pairs of points with
marginals at most Lebesgue measure, the average increase of `log d_ε` is at most
`10 ρ + 2 (1 + ρ) (1 + log (1 + 4 (1 + 3L) σ / (1 + ρ)))`. The turns are handled by Step 1
(`turn_bound`). Between two steps at which a turn moves one of the points, both points move only
vertically, and the growth of their distance is bounded by a maximal function of the variations of
the shears over dyadic arcs and their translates by half their length (Step 2); a stopping-time
argument gives a weak-type bound for this maximal function (Step 3), and integration gives the
lemma (Step 4). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-! ### Bounds and measurability of the truncated distance -/

private theorem pairs_truncDist_pos {ε : ℝ} (hε : 0 < ε) (z w : TwoTorus) :
    0 < truncDist ε z w :=
  lt_max_of_lt_right hε

/-- Two points of the circle `ℝ/ℤ` are at distance at most `1/2`. -/
private theorem pairs_dist_le_half (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (p := (1:ℝ)) (x := x - y) one_ne_zero

/-- Two points of the torus are at distance at most `1`. -/
private theorem pairs_tdist_le_one (z w : TwoTorus) : tdist z w ≤ 1 := by
  unfold tdist
  have h1 := pairs_dist_le_half z.1 w.1
  have h2 := pairs_dist_le_half z.2 w.2
  have h3 := dist_nonneg (x := z.1) (y := w.1)
  have h4 := dist_nonneg (x := z.2) (y := w.2)
  exact (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (1:ℝ))).trans_eq Real.sqrt_one

private theorem pairs_truncDist_le (ε : ℝ) (z w : TwoTorus) : truncDist ε z w ≤ max 1 ε :=
  max_le ((pairs_tdist_le_one z w).trans (le_max_left _ _)) (le_max_right _ _)

/-- `log d_ε` is bounded. -/
private theorem pairs_abs_log_truncDist_le {ε : ℝ} (hε : 0 < ε) (z w : TwoTorus) :
    |Real.log (truncDist ε z w)| ≤ |Real.log ε| + |Real.log (max 1 ε)| := by
  have h1 : Real.log ε ≤ Real.log (truncDist ε z w) := Real.log_le_log hε (le_max_right _ _)
  have h2 : Real.log (truncDist ε z w) ≤ Real.log (max 1 ε) :=
    Real.log_le_log (pairs_truncDist_pos hε z w) (pairs_truncDist_le ε z w)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log ε), le_abs_self (Real.log (max 1 ε)),
    abs_nonneg (Real.log ε), abs_nonneg (Real.log (max 1 ε))]

private theorem pairs_measurable_truncDist {α : Type*} [MeasurableSpace α] (ε : ℝ)
    {f g : α → TwoTorus} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => truncDist ε (f x) (g x) := by
  unfold truncDist tdist
  fun_prop

/-! ### The trajectories and the increases at the steps -/

/-- `z ↦ z_k` preserves area. -/
private theorem pairs_measurePreserving_traj {ms : List Move} (hv : ∀ m ∈ ms, m.Valid)
    (k : ℕ) : MeasurePreserving (traj ms k) volume volume :=
  measurePreserving_compose (fun m hm => hv m (List.mem_of_mem_take hm))

private theorem pairs_measurable_stepIncrease {ε : ℝ} {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) (k : ℕ) :
    Measurable fun p : TwoTorus × TwoTorus => stepIncrease ε ms k p.1 p.2 := by
  have hk := (pairs_measurePreserving_traj hv k).measurable
  have hk' := (pairs_measurePreserving_traj hv (k - 1)).measurable
  unfold stepIncrease
  exact ((pairs_measurable_truncDist ε (hk.fun_comp measurable_fst)
    (hk.fun_comp measurable_snd)).div (pairs_measurable_truncDist ε
      (hk'.fun_comp measurable_fst) (hk'.fun_comp measurable_snd))).log

/-- The increase of `log d_ε` at a step is bounded. -/
private theorem pairs_abs_stepIncrease_le {ε : ℝ} (hε : 0 < ε) (ms : List Move) (k : ℕ)
    (z w : TwoTorus) :
    |stepIncrease ε ms k z w| ≤ 2 * (|Real.log ε| + |Real.log (max 1 ε)|) := by
  unfold stepIncrease
  rw [Real.log_div (pairs_truncDist_pos hε _ _).ne' (pairs_truncDist_pos hε _ _).ne']
  have h1 := pairs_abs_log_truncDist_le hε (traj ms k z) (traj ms k w)
  have h2 := pairs_abs_log_truncDist_le hε (traj ms (k - 1) z) (traj ms (k - 1) w)
  have h3 := abs_sub (Real.log (truncDist ε (traj ms k z) (traj ms k w)))
    (Real.log (truncDist ε (traj ms (k - 1) z) (traj ms (k - 1) w)))
  linarith

/-- A measure with marginals at most Lebesgue measure is finite. -/
private theorem pairs_isFiniteMeasure {μ : Measure (TwoTorus × TwoTorus)} (hμ : MarginalsLe μ) :
    IsFiniteMeasure μ := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (volume : Measure TwoTorus) univ)⟩
  rw [← Set.univ_prod_univ]
  exact (hμ univ MeasurableSet.univ).1

private theorem pairs_integrable_stepIncrease {ε : ℝ} (hε : 0 < ε) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) {μ : Measure (TwoTorus × TwoTorus)} [IsFiniteMeasure μ]
    (k : ℕ) : Integrable (fun p : TwoTorus × TwoTorus => stepIncrease ε ms k p.1 p.2) μ :=
  Integrable.of_bound (pairs_measurable_stepIncrease hv k).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact pairs_abs_stepIncrease_le hε ms k p.1 p.2)

/-- The increase of `log d_ε` over all the steps is the sum of its increases at the steps. -/
private theorem pairs_log_ratio_eq_sum {ε : ℝ} (hε : 0 < ε) (ms : List Move) (z w : TwoTorus) :
    Real.log (truncDist ε (compose ms z) (compose ms w) / truncDist ε z w) =
      ∑ k ∈ Finset.Icc 1 ms.length, stepIncrease ε ms k z w := by
  have h1 : ∀ k, stepIncrease ε ms (1 + k) z w =
      Real.log (truncDist ε (traj ms (k + 1) z) (traj ms (k + 1) w)) -
        Real.log (truncDist ε (traj ms k z) (traj ms k w)) := by
    intro k
    unfold stepIncrease
    rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]
    exact Real.log_div (pairs_truncDist_pos hε _ _).ne' (pairs_truncDist_pos hε _ _).ne'
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [h1]
  rw [Finset.sum_range_sub (fun k => Real.log (truncDist ε (traj ms k z) (traj ms k w)))]
  simp only [traj_length, traj_zero]
  exact Real.log_div (pairs_truncDist_pos hε _ _).ne' (pairs_truncDist_pos hε _ _).ne'

/-! ### The steps at which a turn acts -/

/-- The image of a measure with marginals at most Lebesgue measure under `(z, w) ↦ (f z, f w)`,
for `f` preserving area, has marginals at most Lebesgue measure. -/
private theorem pairs_marginalsLe_map {μ : Measure (TwoTorus × TwoTorus)} (hμ : MarginalsLe μ)
    {f : TwoTorus → TwoTorus} (hf : MeasurePreserving f volume volume) :
    MarginalsLe (μ.map fun p => (f p.1, f p.2)) := by
  intro F hF
  have hT : Measurable fun p : TwoTorus × TwoTorus => (f p.1, f p.2) :=
    (hf.measurable.fun_comp measurable_fst).prodMk (hf.measurable.fun_comp measurable_snd)
  rw [Measure.map_apply hT (hF.prod MeasurableSet.univ),
    Measure.map_apply hT (MeasurableSet.univ.prod hF)]
  have e1 : (fun p : TwoTorus × TwoTorus => (f p.1, f p.2)) ⁻¹' (F ×ˢ univ) =
      (f ⁻¹' F) ×ˢ univ := by
    ext p; simp
  have e2 : (fun p : TwoTorus × TwoTorus => (f p.1, f p.2)) ⁻¹' (univ ×ˢ F) =
      univ ×ˢ (f ⁻¹' F) := by
    ext p; simp
  rw [e1, e2, ← hf.measure_preimage hF.nullMeasurableSet]
  exact hμ _ (hf.measurable hF)

/-- Step 1 for a valid move that is a turn. -/
private theorem pairs_integral_turn_le {ε : ℝ} (hε : 0 < ε) {m : Move} (hm : m.Valid)
    (ht : m.isTurn = true) {ν : Measure (TwoTorus × TwoTorus)} (hν : MarginalsLe ν) :
    ∫ q, Real.log (truncDist ε (m.map q.1) (m.map q.2) / truncDist ε q.1 q.2) ∂ν ≤
      10 * m.turnCost := by
  cases m with
  | turn a₁ a₂ s₁ s₂ k => exact turn_bound hε hm hν
  | shear g => simp [Move.isTurn] at ht

/-- At a step `k` at which a turn acts, the increase of `log d_ε` has integral at most `10` times
the cost of the turn. -/
private theorem pairs_integral_stepIncrease_turn_le {ε : ℝ} (hε : 0 < ε) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) {μ : Measure (TwoTorus × TwoTorus)} (hμ : MarginalsLe μ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 ms.length) (ht : (stepMove ms k).isTurn = true) :
    ∫ p, stepIncrease ε ms k p.1 p.2 ∂μ ≤ 10 * (stepMove ms k).turnCost := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < ms.length := by omega
  have hvalid : (stepMove ms (j + 1)).Valid := by
    rw [stepMove_succ, List.getD_eq_getElem _ _ hj]
    exact hv _ (List.getElem_mem hj)
  have hmeas := (Move.measurePreserving hvalid).measurable
  have htj := (pairs_measurePreserving_traj hv j).measurable
  have hT : Measurable fun p : TwoTorus × TwoTorus => (traj ms j p.1, traj ms j p.2) :=
    (htj.fun_comp measurable_fst).prodMk (htj.fun_comp measurable_snd)
  have hG : Measurable fun q : TwoTorus × TwoTorus =>
      Real.log (truncDist ε ((stepMove ms (j + 1)).map q.1) ((stepMove ms (j + 1)).map q.2) /
        truncDist ε q.1 q.2) :=
    ((pairs_measurable_truncDist ε (hmeas.fun_comp measurable_fst)
      (hmeas.fun_comp measurable_snd)).div
        (pairs_measurable_truncDist ε measurable_fst measurable_snd)).log
  calc ∫ p, stepIncrease ε ms (j + 1) p.1 p.2 ∂μ
      = ∫ q, Real.log (truncDist ε ((stepMove ms (j + 1)).map q.1)
          ((stepMove ms (j + 1)).map q.2) / truncDist ε q.1 q.2)
          ∂(μ.map fun p => (traj ms j p.1, traj ms j p.2)) := by
        rw [integral_map hT.aemeasurable hG.aestronglyMeasurable]
        congr 1
        funext p
        simp only [stepIncrease, traj_succ, Nat.add_sub_cancel]
    _ ≤ 10 * (stepMove ms (j + 1)).turnCost :=
        pairs_integral_turn_le hε hvalid ht
          (pairs_marginalsLe_map hμ (pairs_measurePreserving_traj hv j))

private theorem pairs_turnCost_nonneg (m : Move) : 0 ≤ m.turnCost := by
  cases m with
  | turn a₁ a₂ s₁ s₂ k => exact sq_nonneg _
  | shear g => exact le_rfl

private theorem pairs_sum_getD {β : Type*} [AddCommMonoid β] (f : Move → β) (d : Move)
    (ms : List Move) :
    ∑ k ∈ Finset.range ms.length, f (ms.getD k d) = (ms.map f).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    exact add_comm _ _

/-- The costs of the moves at the steps `1, …, N` add up to the cost `ρ` of the turns. -/
private theorem pairs_sum_turnCost_stepMove (ms : List Move) :
    ∑ k ∈ Finset.Icc 1 ms.length, (stepMove ms k).turnCost = turnCost ms := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl (fun k _ => by rw [add_comm, stepMove_succ])]
  exact pairs_sum_getD _ _ _

/-! ### The steps at which a shear acts -/

private theorem pairs_omegaStar_nonneg (ε : ℝ) (ms : List Move) (a₁ a₂ : ℕ)
    (x : UnitAddCircle) : 0 ≤ omegaStar ε ms a₁ a₂ x := by
  unfold omegaStar
  apply Finset.le_sup'_of_le _ (b := ((0:ℝ), (1:ℝ))) (Finset.mem_insert_self _ _)
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) zero_le_one
  · exact le_rfl

/-- `Ω` is nonnegative. -/
private theorem pairs_bigOmega_nonneg (ε : ℝ) (ms : List Move) (z : TwoTorus) :
    0 ≤ bigOmega ε ms z := by
  unfold bigOmega
  refine Finset.sum_nonneg fun a _ => Real.log_nonneg ?_
  linarith [pairs_omegaStar_nonneg ε ms a (nextStep ms z a) (traj ms a z).1]

/-- Lemma 4 of the paper *Mixing by turns and shears*. The increase of `log d_ε` is the sum of its
increases at the steps; the steps at which a turn acts are bounded on average by `turn_bound`, applied
to the image of `μ` under `(z, w) ↦ (z_{k-1}, w_{k-1})`, whose marginals are at most Lebesgue
measure; the steps at which a shear acts are bounded by `Ω(z) + Ω(w)` (`shear_steps_le`), whose
integral against `μ` is at most `2 ∫ Ω` (`bigOmega_integral`). -/
theorem pairs_bound : PairsBound := by
  intro ε hε hε1 ms hv μ hμ
  haveI : IsFiniteMeasure μ := pairs_isFiniteMeasure hμ
  obtain ⟨hΩm, hΩi, hΩle⟩ := bigOmega_integral hε hε1 hv
  have hint : ∀ k, Integrable (fun p : TwoTorus × TwoTorus => stepIncrease ε ms k p.1 p.2) μ :=
    fun k => pairs_integrable_stepIncrease hε hv k
  have hsplit : ∀ p : TwoTorus × TwoTorus,
      Real.log (truncDist ε (compose ms p.1) (compose ms p.2) / truncDist ε p.1 p.2) =
        (∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => (stepMove ms k).isTurn = false),
          stepIncrease ε ms k p.1 p.2) +
        ∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => ¬ (stepMove ms k).isTurn = false),
          stepIncrease ε ms k p.1 p.2 := by
    intro p
    rw [pairs_log_ratio_eq_sum hε]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp only [hsplit]
  rw [integral_add (integrable_finsetSum _ fun k _ => hint k)
    (integrable_finsetSum _ fun k _ => hint k)]
  -- The steps at which a shear acts.
  have hfst : Measure.map Prod.fst μ ≤ volume := Measure.le_iff.mpr fun F hF => by
    rw [Measure.map_apply measurable_fst hF, ← Set.prod_univ]
    exact (hμ F hF).1
  have hsnd : Measure.map Prod.snd μ ≤ volume := Measure.le_iff.mpr fun F hF => by
    rw [Measure.map_apply measurable_snd hF, ← Set.univ_prod]
    exact (hμ F hF).2
  have hi1 : Integrable (fun p : TwoTorus × TwoTorus => bigOmega ε ms p.1) μ :=
    (integrable_map_measure hΩm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hΩi.mono_measure hfst)
  have hi2 : Integrable (fun p : TwoTorus × TwoTorus => bigOmega ε ms p.2) μ :=
    (integrable_map_measure hΩm.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hΩi.mono_measure hsnd)
  have hl1 : ∫ p, bigOmega ε ms p.1 ∂μ ≤ ∫ z, bigOmega ε ms z := by
    rw [← integral_map measurable_fst.aemeasurable hΩm.aestronglyMeasurable]
    exact integral_mono_measure hfst
      (Filter.Eventually.of_forall (pairs_bigOmega_nonneg ε ms)) hΩi
  have hl2 : ∫ p, bigOmega ε ms p.2 ∂μ ≤ ∫ z, bigOmega ε ms z := by
    rw [← integral_map measurable_snd.aemeasurable hΩm.aestronglyMeasurable]
    exact integral_mono_measure hsnd
      (Filter.Eventually.of_forall (pairs_bigOmega_nonneg ε ms)) hΩi
  have hshear : ∫ p, (∑ k ∈ (Finset.Icc 1 ms.length).filter
        (fun k => (stepMove ms k).isTurn = false), stepIncrease ε ms k p.1 p.2) ∂μ ≤
      ∫ p, (bigOmega ε ms p.1 + bigOmega ε ms p.2) ∂μ :=
    integral_mono (integrable_finsetSum _ fun k _ => hint k) (hi1.add hi2)
      (fun p => shear_steps_le hε hv p.1 p.2)
  rw [integral_add hi1 hi2] at hshear
  -- The steps at which a turn acts.
  have hturn : ∫ p, (∑ k ∈ (Finset.Icc 1 ms.length).filter
        (fun k => ¬ (stepMove ms k).isTurn = false), stepIncrease ε ms k p.1 p.2) ∂μ ≤
      10 * turnCost ms := by
    rw [integral_finsetSum _ fun k _ => hint k]
    calc ∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => ¬ (stepMove ms k).isTurn = false),
          ∫ p, stepIncrease ε ms k p.1 p.2 ∂μ
        ≤ ∑ k ∈ (Finset.Icc 1 ms.length).filter (fun k => ¬ (stepMove ms k).isTurn = false),
          10 * (stepMove ms k).turnCost := Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_filter] at hk
          exact pairs_integral_stepIncrease_turn_le hε hv hμ hk.1 (by simpa using hk.2)
      _ ≤ ∑ k ∈ Finset.Icc 1 ms.length, 10 * (stepMove ms k).turnCost :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            linarith [pairs_turnCost_nonneg (stepMove ms k)]
      _ = 10 * turnCost ms := by rw [← Finset.mul_sum, pairs_sum_turnCost_stepMove]
  linarith

end Bressan.Turns
