import Bressan.TwoDirectionsStretchTurns
import Bressan.TwoDirectionsAreaProfile


/-! # Centered averages of the variation along a trajectory -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ENNReal
namespace Bressan.TwoDirections.Stretch

theorem bandMass_nonneg (f : StepProfile) (x r : ℝ) : 0 ≤ f.bandMass x r := by
  unfold StepProfile.bandMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem centeredSum_nonneg (ε : ℝ) (f : StepProfile) (x : UnitAddCircle) : 0 ≤ centeredSum ε f x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (bandMass_nonneg _ _ _) (by positivity)

private theorem preserving_rep_zero :
    MeasurePreserving (fun x : UnitAddCircle => (AddCircle.equivIco 1 0 x : ℝ)) volume
      (volume.restrict (Ico (0:ℝ) 1)) := by
  have hmk : MeasurePreserving ((↑):ℝ → UnitAddCircle) (volume.restrict (Ico (0:ℝ) 1)) volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa using AddCircle.measurePreserving_mk 1 0
  refine ⟨measurable_rep _, ?_⟩
  rw [← hmk.map_eq, Measure.map_map (measurable_rep _) hmk.measurable]
  calc _ = Measure.map id _ := Measure.map_congr (ae_restrict_mem measurableSet_Ico |>.mono fun x hx => by
    apply Turns.Step1.rep_coe
    simpa using hx)
       _ = _ := Measure.map_id

private theorem bandMass_zero {f : StepProfile} (h : f.variation = 0) (x r : ℝ) :
    f.bandMass x r = 0 := by
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ f.cuts) => abs_nonneg (f.jump p))).1 h
  exact Finset.sum_eq_zero fun p hp => by rw [hj _ hp, zero_mul]

private theorem integrable_bandMass (f : StepProfile) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => f.bandMass x r) (Ico (0:ℝ) 1) := by
  by_cases h : f.variation = 0
  · simp only [bandMass_zero h, integrableOn_zero]
  · by_contra hn
    have h' := f.integral_bandMass hr.le
    rw [integral_undef hn] at h'
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') h) h'.symm

theorem integral_comp_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {f : β → ℝ} (hf : Measurable f) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable]

theorem integrable_centeredSum (ε : ℝ) (f : StepProfile) : Integrable (centeredSum ε f) := by
  apply integrable_finsetSum
  intro j _
  exact (preserving_rep_zero.integrable_comp_of_integrable (integrable_bandMass f (by positivity : 0 < (2:ℝ)⁻¹^j))).div_const _

theorem integral_centeredSum (ε : ℝ) (f : StepProfile) :
    ∫ x, centeredSum ε f x = scaleCount ε * f.variation := by
  unfold centeredSum
  have hi (j : ℕ) : Integrable (fun x : UnitAddCircle => f.bandMass (AddCircle.equivIco 1 0 x : ℝ)
      ((2:ℝ)⁻¹^j) / (2*(2:ℝ)⁻¹^j)) :=
    (preserving_rep_zero.integrable_comp_of_integrable (integrable_bandMass f (by positivity : 0 < (2:ℝ)⁻¹^j))).div_const _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_div]
  simp_rw [integral_comp_preserving preserving_rep_zero (f.measurable_bandMass _)]
  have h (j : ℕ) := f.integral_bandMass (by positivity : 0 ≤ (2:ℝ)⁻¹^j)
  simp_rw [h]
  simp [nsmul_eq_mul]

theorem measurable_centeredSum (ε : ℝ) (f : StepProfile) : Measurable (centeredSum ε f) :=
  Finset.measurable_fun_sum _ fun j _ => ((f.measurable_bandMass ((2:ℝ)⁻¹^j)).comp (measurable_rep 0)).div_const _

private theorem centered_move (ε : ℝ) (m : StepMove) :
    (∀ z, 0 ≤ m.centeredSum ε z) ∧ Measurable (m.centeredSum ε) ∧ Integrable (m.centeredSum ε) ∧
      ∫ z, m.centeredSum ε z = scaleCount ε * m.variation := by
  haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hv : MeasurePreserving (@Prod.fst UnitAddCircle UnitAddCircle) volume volume :=
    measurePreserving_fst
  have hh : MeasurePreserving (@Prod.snd UnitAddCircle UnitAddCircle) volume volume :=
    measurePreserving_snd
  cases m with
  | turn | idle => exact ⟨fun _ => le_rfl, measurable_const, integrable_const _, by simp [StepMove.centeredSum, StepMove.variation]⟩
  | shear s => cases s with
    | vertical f =>
      exact ⟨fun z => centeredSum_nonneg _ _ _, (measurable_centeredSum _ _).comp hv.measurable,
        hv.integrable_comp_of_integrable (integrable_centeredSum _ _),
        (integral_comp_preserving hv (measurable_centeredSum _ _)).trans (integral_centeredSum _ _)⟩
    | horizontal f =>
      exact ⟨fun z => centeredSum_nonneg _ _ _, (measurable_centeredSum _ _).comp hh.measurable,
        hh.integrable_comp_of_integrable (integrable_centeredSum _ _),
        (integral_comp_preserving hh (measurable_centeredSum _ _)).trans (integral_centeredSum _ _)⟩

theorem integral_traj_centered {ε : ℝ} (m : StepMove)
    (w : List StepMove) (hw : ∀ s ∈ w, s.Valid) (i : ℕ) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    Integrable (fun p : Pair => m.centeredSum ε (trajectory w i p.1)) μ ∧
    (∫ p : Pair, m.centeredSum ε (trajectory w i p.1) ∂μ) ≤ scaleCount ε * m.variation := by
  obtain ⟨h₀,hm,hI,hV⟩ := centered_move ε m
  let f : Turns.TwoTorus → ℝ := fun z => m.centeredSum ε (trajectory w i z)
  have ht := measurePreserving_traj w hw i
  have hfm : Measurable f := hm.comp ht.measurable
  have hfI : Integrable f := ht.integrable_comp_of_integrable hI
  refine ⟨(integrable_map_measure hfm.aestronglyMeasurable measurable_fst.aemeasurable).1
    (hfI.mono_measure (marginals_fst_le hμ)), ?_⟩
  change (∫ p, f p.1 ∂μ) ≤ _
  rw [← integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
  refine (integral_mono_measure (marginals_fst_le hμ) (ae_of_all _ fun z => h₀ _) hfI).trans ?_
  rw [integral_comp_preserving ht hm, hV]

theorem integral_portionSum_bound (ε : ℝ) (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, portionSum ε w p.1 0 w.length ∂μ) ≤ scaleCount ε * totalVariation w := by
  unfold portionSum
  rw [Nat.Ico_zero_eq_range, integral_finsetSum _ fun i _ => (integral_traj_centered (ε := ε) _ w hw i hμ).1]
  calc _ ≤ ∑ i ∈ Finset.range w.length, (scaleCount ε:ℝ)*(w.getD i .idle).variation :=
           Finset.sum_le_sum fun i _ => (integral_traj_centered _ w hw i hμ).2
       _ = _ := by rw [← Finset.mul_sum, sum_getD]; rfl

end Bressan.TwoDirections.Stretch
