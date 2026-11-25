import Bressan.PairsScaling
import Bressan.RepairAddresses

/-! Quantitative bridge from the actual guarded word to the dyadic repair. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule Bressan.Repair
variable (P : ℝ) [hP : Fact (0 < P)]

theorem unitFailed_cover {B : ℤ} (bp : 0 < B) (top n : ℕ) (dyadic : P=(2:ℝ)^(n+1)) :
    coversFailed (unitGuardedBlue P bp top) (unitFailingPairs P bp top) n unitRoot := by
  apply coversFailed_unit_of_left_endpoints
  intro i hi
  have null_y : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    have e : {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0}:Set ℝ) := by ext p; simp
    rw [e]
    change (volume.prod volume) _ = 0
    simp [Measure.prod_prod]
  filter_upwards [show ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 from
    (ae_iff.mpr (by simpa using null_y))] with p py
  intro inside lo up same
  have shift : sample P (p + (1/(2:ℝ)^(n+1),0)) = cylinderMate P (sample P p) := by
    apply Prod.ext
    · change (p.1+1/(2:ℝ)^(n+1))*P = p.1*P+1
      rw [← dyadic]; field_simp [hP.out.ne']
    · change (((p.2+0)*P:ℝ):AddCircle P) = _
      rw [add_zero]; rfl
  have mateSame : guardedBlue P bp top (sample P p) ↔ guardedBlue P bp top (cylinderMate P (sample P p)) := by
    rw [← shift]; exact same
  have xlt : p.1*P < P := (mul_lt_mul_of_pos_right inside.1.2 hP.out).trans_eq (one_mul P)
  refine ⟨⟨⟨xlt,(i:ℤ),by positivity,?_,?_⟩, mateSame⟩, Set.mem_univ _, ?_⟩
  · change ((2*(i:ℤ):ℤ):ℝ) ≤ p.1*P
    push_cast
    linarith [show P*p.1 = (2:ℝ)^(n+1)*p.1 by rw [dyadic]]
  · change p.1*P < ((2*(i:ℤ)+1:ℤ):ℝ)
    push_cast
    linarith [show P*p.1 = (2:ℝ)^(n+1)*p.1 by rw [dyadic]]
  · exact ⟨lt_of_le_of_ne inside.2.1 (fun eq => py eq.symm),inside.2.2.le⟩

/-- The actual physical terminal coloring needs repair on at most this
fraction of dyadic squares of side 2/P. -/
theorem actual_bad_area {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top n : ℕ) (fit : P=(period B top:ℝ)) (dyadic : P=(2:ℝ)^(n+1)) :
    bad (fractions (unitGuardedBlue P bp top) n unitRoot) ≤ 4*((8*((top:ℝ)+2)+2)/(B:ℝ)) := by
  let E := unitGuardedBlue P bp top
  let F := unitFailingPairs P bp top
  have failed := unitFailingPairs_bound P hB ev bp top fit
  have br : 0 < (B:ℝ) := by exact_mod_cast bp
  have cap : volume.real (F ∩ unitRoot.region) ≤ (8*((top:ℝ)+2)+2)/(B:ℝ) := by
    have upper := (measure_mono (inter_subset_left (s := F) (t := unitRoot.region)) (μ := volume)).trans failed
    have lr := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
    simpa [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ (8*((top:ℝ)+2)+2)/(B:ℝ))] using lr
  have total := bad_le_global_failure E F (measurableSet_unitGuardedBlue P bp top)
    (measurableSet_unitFailingPairs P bp top) n unitRoot (unitFailed_cover P bp top n dyadic)
  exact total.trans (by simpa [unitRoot] using (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 4)))

end Bressan.Pairs
