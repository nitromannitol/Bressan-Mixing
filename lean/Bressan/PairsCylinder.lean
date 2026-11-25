import Bressan.PairsEvents
import Bressan.ScheduleMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The concrete guarded schedule can be run on ℝ × AddCircle P. Rotations
use the representatives in (0,P]; the horizontal shears use circle addition. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory
open Bressan.Schedule

variable (P : ℝ) [Fact (0 < P)]

def liftCyl (p : ℝ × AddCircle P) : ℝ × ℝ :=
  (p.1, (AddCircle.equivIoc P 0 p.2 : ℝ))
def projCyl (p : ℝ × ℝ) : ℝ × AddCircle P := (p.1, p.2)
def boxMeasure : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc 0 P))

theorem liftCyl_preserving : MeasurePreserving (liftCyl P) volume (boxMeasure P) := by
  have hp := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) (0+P)))).comp
    (AddCircle.measurePreserving_equivIoc P (a := 0))
  have both := (MeasurePreserving.id (volume : Measure ℝ)).prod hp
  change MeasurePreserving (Prod.map id (fun z : AddCircle P => (AddCircle.equivIoc P 0 z : ℝ))) (volume.prod volume) (volume.prod (volume.restrict (Ioc 0 P)))
  have idx : volume.restrict (Ioc (0:ℝ) (0+P)) = volume.restrict (Ioc (0:ℝ) P) := by rw [zero_add]
  rw [idx] at both
  exact both

theorem projCyl_preserving : MeasurePreserving (projCyl P) (boxMeasure P) volume := by
  have hp := AddCircle.measurePreserving_mk P 0
  have both := (MeasurePreserving.id (volume : Measure ℝ)).prod hp
  change MeasurePreserving (Prod.map id ((↑) : ℝ → AddCircle P)) (volume.prod (volume.restrict (Ioc 0 P))) (volume.prod volume)
  simpa only [zero_add] using both

omit [Fact (0 < P)] in
theorem boxMeasure_eq : boxMeasure P = volume.restrict (univ ×ˢ Ioc (0:ℝ) P) := by
  change volume.prod (volume.restrict (Ioc 0 P)) = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem columnTurns_box_preserving (left : ℝ) {side : ℝ} (hs : 0 ≤ side)
    (n : ℕ) (fit : (n:ℝ)*side ≤ P) :
    MeasurePreserving (columnTurns left side n) (boxMeasure P) (boxMeasure P) := by
  let f := columnTurns left side n
  have hf := columnTurns_preserving left side n
  have hi : f ⁻¹' (univ ×ˢ Ioc (0:ℝ) P) = univ ×ˢ Ioc (0:ℝ) P := by
    ext p
    simpa [f] using columnTurns_vertical_box hs left n fit p
  rw [boxMeasure_eq]
  refine ⟨hf.measurable, ?_⟩
  have h := Measure.restrict_map (μ := (volume : Measure (ℝ × ℝ))) hf.measurable
    ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) P)))
  rw [hf.map_eq, ← show f = columnTurns left side n from rfl, hi] at h
  exact h.symm

def cylTurn (left side : ℝ) (n : ℕ) : ℝ × AddCircle P → ℝ × AddCircle P :=
  projCyl P ∘ columnTurns left side n ∘ liftCyl P

theorem cylTurn_preserving (left : ℝ) {side : ℝ} (hs : 0 ≤ side)
    (n : ℕ) (fit : (n:ℝ)*side ≤ P) :
    MeasurePreserving (cylTurn P left side n) volume volume :=
  (projCyl_preserving P).comp ((columnTurns_box_preserving P left hs n fit).comp (liftCyl_preserving P))

theorem cylTurn_confined (left side : ℝ) (n : ℕ) :
    Confined (Prod.fst ⁻¹' Ico left (left+side)) (cylTurn P left side n) := by
  have left_inv (p : ℝ × AddCircle P) : projCyl P (liftCyl P p) = p := by
    rcases p with ⟨x,y⟩
    simp [projCyl,liftCyl]
  constructor
  · intro p hp
    rcases columnTurns_footprint left side n (liftCyl P p) with fix | active
    · simpa only [cylTurn, Function.comp_apply,fix,left_inv] using hp
    · exact active.2
  · intro p hp
    rcases columnTurns_footprint left side n (liftCyl P p) with fix | active
    · exact (congrArg (projCyl P) fix).trans (left_inv p)
    · exact False.elim (hp active.1)

theorem vertical_preserving (v : ℝ → AddCircle P) (hv : Measurable v) :
    MeasurePreserving (Strips.vertical v) volume volume := by
  let g (x : ℝ) (y : AddCircle P) := y + v x
  have hm : Measurable (fun p : ℝ × AddCircle P => g p.1 p.2) := measurable_snd.add (hv.comp measurable_fst)
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm
    (Filter.Eventually.of_forall (fun x => (measurePreserving_add_right volume (v x)).map_eq))

theorem cyl_pulse_preserving (t back : ℝ) (d : AddCircle P) :
    MeasurePreserving (Strips.vertical (Strips.pulse t back d)) volume volume := by
  apply vertical_preserving
  exact Measurable.ite measurableSet_Ioo measurable_const measurable_const

theorem cyl_adjustment_preserving (s : Strips) (d : AddCircle P) :
    MeasurePreserving (Strips.vertical (s.adjustment d)) volume volume := by
  apply vertical_preserving
  exact Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

end Bressan.Pairs
