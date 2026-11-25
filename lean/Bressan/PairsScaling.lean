import Bressan.PairsMass
import Bressan.PairsDomino

/-! Transfer the actual endpoint and its failing leaf set from the raw
P-by-P cylinder to the physical unit-square grid used for dyadic repair. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [hP : Fact (0 < P)]

def areaFactor : ENNReal := ENNReal.ofReal P⁻¹ * ENNReal.ofReal P⁻¹

def sample (v : ℝ × ℝ) : ℝ × AddCircle P := (v.1*P,((v.2*P:ℝ):AddCircle P))

theorem sample_preserving : MeasurePreserving (sample P)
    (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) (areaFactor P • volume) := by
  let α := ENNReal.ofReal P⁻¹
  let f : ℝ → ℝ := fun x => x*P
  have scale : MeasurePreserving f volume (α • volume) := by
    refine ⟨measurable_id.mul_const P, ?_⟩
    simpa only [α,abs_of_pos (inv_pos.mpr hP.out)] using Real.map_volume_mul_right hP.out.ne'
  have eq : f ⁻¹' Ioc 0 P = Ioc (0:ℝ) 1 := by
    ext x
    change (0 < x*P ∧ x*P ≤ P) ↔ (0 < x ∧ x ≤ 1)
    rw [mul_pos_iff_of_pos_right hP.out]
    have one : x*P ≤ P ↔ x ≤ 1 := by
      have step : x*P ≤ 1*P ↔ x ≤ 1 := mul_le_mul_iff_left₀ hP.out
      simpa only [one_mul] using step
    exact and_congr_right (fun _ => one)
  have localScale : MeasurePreserving f (volume.restrict (Ioc (0:ℝ) 1)) (α • volume.restrict (Ioc 0 P)) := by
    refine ⟨scale.measurable,?_⟩
    have hh := Measure.restrict_map (μ := (volume : Measure ℝ)) scale.measurable
      (measurableSet_Ioc : MeasurableSet (Ioc 0 P))
    rw [scale.map_eq,eq, Measure.restrict_smul] at hh
    exact hh.symm
  have mk : MeasurePreserving ((↑):ℝ→AddCircle P) (α • volume.restrict (Ioc 0 P)) (α • volume) := by
    have mk' := AddCircle.measurePreserving_mk P 0
    exact ⟨mk'.measurable,by rw [Measure.map_smul]; simpa only [zero_add] using congrArg (α • ·) mk'.map_eq⟩
  have prod := scale.prod (mk.comp localScale)
  change MeasurePreserving (Prod.map f (((↑) : ℝ → AddCircle P) ∘ f)) _ _
  have law : (α • (volume:Measure ℝ)).prod (α • (volume:Measure (AddCircle P))) =
      areaFactor P • volume := by
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
    rfl
  rw [← law]
  exact prod

def unitGuardedBlue {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × ℝ) :=
  {v | guardedBlue P bp top (sample P v)}

def unitFailingPairs {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × ℝ) :=
  sample P ⁻¹' failedLeaves P bp top ∩ (univ ×ˢ Ioc 0 1)

omit hP in
theorem measurableSet_leftLeaves : MeasurableSet (leftLeaves P) := by
  have eq : leftLeaves P = Prod.fst ⁻¹' Iio P ∩
      ⋃ k : ℕ, Prod.fst ⁻¹' Ico (2*(k:ℝ)) (2*k+1) := by
    ext a
    constructor
    · rintro ⟨hp,k,hk,hx⟩
      have hc : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      exact ⟨hp, mem_iUnion.mpr ⟨k.toNat, by simpa [hc] using hx⟩⟩
    · rintro ⟨hp,h⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨hp,k,by positivity,by simpa using hk⟩
  rw [eq]
  exact (measurableSet_Iio.preimage measurable_fst).inter
    (MeasurableSet.iUnion fun _ => measurableSet_Ico.preimage measurable_fst)

theorem measurableSet_guardedBlue {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurableSet {a | guardedBlue P bp top a} := by
  have m : Measurable (phaseOf P P) := measurable_fract.comp
    ((liftCyl_preserving P).measurable.snd.div_const P)
  exact measurableSet_Ioo.preimage (m.comp (guardedEndpoint_preserving P bp top).measurable)

theorem measurableSet_failedLeaves {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurableSet (failedLeaves P bp top) := by
  let E := {a | guardedBlue P bp top a}
  let F := cylinderMate P ⁻¹' E
  have e : MeasurableSet E := measurableSet_guardedBlue P bp top
  have f : MeasurableSet F := e.preimage (cylinderMate_preserving P).measurable
  have eq : failedLeaves P bp top = leftLeaves P ∩ ((E ∩ F) ∪ (Eᶜ ∩ Fᶜ)) := by
    ext a
    change (_ ∧ (_ ↔ _)) ↔ _ ∧ (_ ∧ _ ∨ ¬ _ ∧ ¬ _)
    tauto
  rw [eq]; exact (measurableSet_leftLeaves P).inter ((e.inter f).union (e.compl.inter f.compl))

theorem measurableSet_unitGuardedBlue {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurableSet (unitGuardedBlue P bp top) :=
  (measurableSet_guardedBlue P bp top).preimage (sample_preserving P).measurable

theorem measurableSet_unitFailingPairs {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurableSet (unitFailingPairs P bp top) :=
  ((measurableSet_failedLeaves P bp top).preimage (sample_preserving P).measurable).inter
    (MeasurableSet.univ.prod measurableSet_Ioc)

theorem unitFailingPairs_area {B : ℤ} (bp : 0 < B) (top : ℕ) :
    volume (unitFailingPairs P bp top) = areaFactor P * volume (failedLeaves P bp top) := by
  let F := failedLeaves P bp top
  have hm := sample_preserving P
  have hf : MeasurableSet F := measurableSet_failedLeaves P bp top
  have eq : (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioc 0 1) := by
    change _ = (volume.prod volume).restrict _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have h := congrArg (fun (μ : Measure (ℝ × AddCircle P)) => μ F) hm.map_eq
  rw [Measure.map_apply hm.measurable hf,eq,Measure.restrict_apply (hf.preimage hm.measurable),
    Measure.smul_apply] at h
  exact h

/-- This is (8J+10)/B, with top=J-1. -/
theorem unitFailingPairs_bound {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    volume (unitFailingPairs P bp top) ≤ ENNReal.ofReal ((8*((top:ℝ)+2)+2)/(B:ℝ)) := by
  have br : 0 < (B:ℝ) := by exact_mod_cast bp
  have hp : 0 < P := hP.out
  rw [unitFailingPairs_area]
  calc
    _ ≤ areaFactor P * ((top+2:ℕ)*(ENNReal.ofReal (P*P)*ENNReal.ofReal (8/(B:ℝ))) +
        ENNReal.ofReal (2*(P*P)/(B:ℝ))) := by gcongr; exact failedLeaves_bound P hB ev bp top fit
    _ = _ := by
      have nat : ((top+2:ℕ):ENNReal) = ENNReal.ofReal ((top:ℝ)+2) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
      rw [nat]
      unfold areaFactor
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity : 0 ≤ P*P),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (top:ℝ)+2), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hp.ne']

end Bressan.Pairs
