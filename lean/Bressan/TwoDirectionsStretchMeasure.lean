import Bressan.TwoDirectionsStretchDefs
import Bressan.TurnsStep1
import Bressan.TurnsPairsWeakBasic
import Bressan.TurnsTheoremMeasure

/-! # Area and marginal bounds for step words -/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace Bressan.TwoDirections.Stretch

theorem measurable_value (f : StepProfile) : Measurable f.value := by
  unfold StepProfile.value
  refine measurable_const.add (Finset.measurable_fun_sum _ fun a _ => ?_)
  exact Measurable.ite (measurableSet_le measurable_const measurable_fract) measurable_const measurable_const

theorem measurable_rep (a : ℝ) : Measurable fun x : UnitAddCircle => (AddCircle.equivIco 1 a x : ℝ) :=
  Turns.Step1.measurable_rep a

private theorem vertical_preserves {v : UnitAddCircle → UnitAddCircle} (hv : Measurable v) :
    MeasurePreserving (fun z : Turns.TwoTorus => (z.1,z.2+v z.1)) volume volume :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => y + v x)
    (measurable_snd.add (hv.comp measurable_fst))
    (Filter.Eventually.of_forall fun _ => map_add_right_eq_self volume _)

theorem measurable_profile_circle (f : StepProfile) :
    Measurable fun x : UnitAddCircle => (f.value (AddCircle.equivIco 1 0 x : ℝ) : UnitAddCircle) :=
  AddCircle.measurable_mk'.comp ((measurable_value f).comp (measurable_rep 0))

theorem measurePreserving_step {m : StepMove} (hm : m.Valid) :
    MeasurePreserving m.toMove.map volume volume := by
  cases m with
  | turn a b u v k => exact Turns.Move.measurePreserving (m := .turn a b u v k) hm
  | shear s =>
    cases s with
    | vertical f => exact vertical_preserves (measurable_profile_circle f)
    | horizontal f =>
      exact Measure.measurePreserving_swap.comp
        ((vertical_preserves (measurable_profile_circle f)).comp Measure.measurePreserving_swap)
  | idle =>
    exact Turns.Move.measurePreserving Turns.PairsWeak.shear_zero_valid

theorem measurePreserving_stepWord (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) :
    MeasurePreserving (compose (w.map StepMove.toMove)) volume volume := by
  induction w with
  | nil => exact MeasurePreserving.id volume
  | cons m w ih =>
    exact (ih fun j hj => hw j (List.mem_cons_of_mem _ hj)).comp
      (measurePreserving_step (hw m List.mem_cons_self))

theorem measurePreserving_traj (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (n : ℕ) :
    MeasurePreserving (trajectory w n) volume volume :=
  measurePreserving_stepWord _ (fun m hm => hw m (List.mem_of_mem_take hm))

theorem measurePreserving_undo (s : StepShear) : MeasurePreserving (undoShear s) volume volume := by
  cases s with
  | vertical f =>
    change MeasurePreserving (fun z : Turns.TwoTorus => (z.1, z.2 - _)) volume volume
    simpa only [sub_eq_add_neg, Pi.neg_apply] using vertical_preserves (measurable_profile_circle f).neg
  | horizontal f =>
    have h := Measure.measurePreserving_swap.comp
      ((vertical_preserves (measurable_profile_circle f).neg).comp Measure.measurePreserving_swap)
    change MeasurePreserving (fun z : Turns.TwoTorus => (z.1 - _, z.2)) volume volume
    rw [Measure.volume_eq_prod]
    simpa only [sub_eq_add_neg, Function.comp_def, Prod.swap, Pi.neg_apply] using h

theorem referenceLabel_preserves (w : List StepMove) (hw : ∀ m ∈ w, m.Valid) (a j i : ℕ) :
    MeasurePreserving (referenceLabel w a j i) volume volume := by
  have h (s : List StepShear) :
      MeasurePreserving (fun x => s.foldl (fun z m => undoShear m z) x) volume volume := by
    induction s with
    | nil => exact MeasurePreserving.id volume
    | cons m s ih => exact ih.comp (measurePreserving_undo m)
  exact (h _).comp (measurePreserving_traj w hw _)

theorem measurable_stretch (ε : ℝ) {φ : Turns.TwoTorus → Turns.TwoTorus} (hφ : Measurable φ) :
    Measurable (positiveStretch ε φ) :=
  measurable_const.max ((Turns.TheoremOne.measurable_truncDist_comp ε hφ).div
    (Turns.TheoremOne.measurable_truncDist_comp ε measurable_id)).log

theorem stretch_nonneg (ε : ℝ) (φ : Turns.TwoTorus → Turns.TwoTorus) (p : Pair) :
    0 ≤ positiveStretch ε φ p := le_max_left _ _

theorem stretch_le_log {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (φ : Turns.TwoTorus → Turns.TwoTorus)
    (p : Pair) : positiveStretch ε φ p ≤ Real.log (1/ε) := by
  have hl := Turns.TheoremOne.abs_log_div_truncDist_le hε hε₁.le (φ p.1) (φ p.2) p.1 p.2
  exact max_le ((abs_nonneg _).trans hl) ((le_abs_self _).trans hl)

theorem finiteMeasure {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) : IsFiniteMeasure μ := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (volume : Measure Turns.TwoTorus) univ)⟩
  rw [← univ_prod_univ]
  exact (hμ univ MeasurableSet.univ).1

theorem pair_mass_le_one {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) : μ.real univ ≤ 1 := by
  have h := (hμ univ MeasurableSet.univ).1
  rw [univ_prod_univ, Turns.PairsWeak.volume_univ_torus] at h
  simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h

theorem marginals_fst_le {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    μ.map Prod.fst ≤ volume := by
  refine Measure.le_iff.2 fun F hF => ?_
  rw [Measure.map_apply measurable_fst hF, ← Set.prod_univ]
  exact (hμ F hF).1

theorem marginals_snd_le {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    μ.map Prod.snd ≤ volume := by
  refine Measure.le_iff.2 fun F hF => ?_
  rw [Measure.map_apply measurable_snd hF, ← Set.univ_prod]
  exact (hμ F hF).2

theorem marginals_map {μ : Measure Pair} (hμ : Turns.MarginalsLe μ)
    {f : Turns.TwoTorus → Turns.TwoTorus} (hf : MeasurePreserving f volume volume) :
    Turns.MarginalsLe (μ.map fun p => (f p.1,f p.2)) := by
  have hT : Measurable (fun p : Pair => (f p.1, f p.2)) := (hf.measurable.comp (@measurable_fst Turns.TwoTorus Turns.TwoTorus _ _)).prodMk
    (hf.measurable.comp measurable_snd)
  intro F hF
  rw [Measure.map_apply hT (hF.prod MeasurableSet.univ), Measure.map_apply hT (MeasurableSet.univ.prod hF)]
  have h := hμ (f ⁻¹' F) (hf.measurable hF)
  rw [hf.measure_preimage hF.nullMeasurableSet] at h
  convert h using 2 <;> congr 1

theorem integral_turn_positive {ε : ℝ} (hε : 0 < ε) {a b u v : ℝ} {k : Turns.TurnKind}
    (hv : (Turns.Move.turn a b u v k).Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    (∫ p, positiveStretch ε (Turns.Move.turn a b u v k).map p ∂μ) ≤ 10 * max u v ^ 2 := by
  let φ := (Turns.Move.turn a b u v k).map
  let f : Pair → ℝ := fun p => Real.log (Turns.truncDist ε (φ p.1) (φ p.2) / Turns.truncDist ε p.1 p.2)
  have hf : Measurable f := ((Turns.TheoremOne.measurable_truncDist_comp ε
    (Turns.Move.measurePreserving hv).measurable).div (Turns.TheoremOne.measurable_truncDist_comp ε measurable_id)).log
  let E := {p | 0 ≤ f p}
  have hE : MeasurableSet E := measurableSet_le measurable_const hf
  have hrestrict : Turns.MarginalsLe (μ.restrict E) := fun F hF =>
    ⟨(Measure.restrict_le_self (s := E) (μ := μ) _).trans (hμ F hF).1,
      (Measure.restrict_le_self (s := E) (μ := μ) _).trans (hμ F hF).2⟩
  have heq : positiveStretch ε φ = E.indicator f := by
    funext p
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]; exact max_eq_right hp
    · rw [indicator_of_notMem hp]; exact max_eq_left (le_of_not_ge hp)
  change (∫ p, positiveStretch ε φ p ∂μ) ≤ _
  rw [heq, integral_indicator hE]
  exact Turns.turn_bound hε hv hrestrict

end Bressan.TwoDirections.Stretch
