import Bressan.RepairBalance
import Bressan.RepairRecursion
import Bressan.PairsDomino

/-! # From the actual failing-particle set to the sparse dyadic repair budget -/
noncomputable section
namespace Bressan.Repair
open Set MeasureTheory
open scoped ENNReal

def SquareCell.domino (s : SquareCell) : Pairs.LeafSquare := ⟨s.x,s.y,s.side,s.pos⟩

theorem SquareCell.domino_region_ae (s : SquareCell) :
    s.domino.region =ᵐ[volume] s.region :=
  Measure.set_prod_ae_eq Ico_ae_eq_Ioc Ico_ae_eq_Ioc

theorem SquareCell.domino_failing_subset (s : SquareCell) (E : Set ProductPlane) :
    s.domino.failing E ⊆ s.domino.region := by
  rintro p ⟨⟨⟨hx,hx'⟩,hy⟩,_⟩
  exact ⟨⟨hx,by dsimp [domino] at *; linarith [s.pos]⟩,hy⟩

/-- A supplied global exceptional set needs to contain only the genuinely
monochromatic ordered left endpoints in each physical leaf, up to null sets. -/
def coversFailed (E F : Set ProductPlane) : (n : ℕ) → SquareCell → Prop
  | 0,s => ∀ᵐ p ∂volume, p ∈ s.domino.failing E → p ∈ F
  | n+1,s => ∀ i, coversFailed E F n (s.child i)

private lemma normalized_local (E F : Set ProductPlane) (hE : MeasurableSet E) (s : SquareCell)
    (cov : coversFailed E F 0 s) :
    let p := volume.real (E ∩ s.region) / s.side^2
    let d := volume.real (F ∩ s.region) / s.side^2
    0 ≤ d ∧ 1/2-d ≤ p ∧ 1/2-d ≤ 1-p := by
  have fin : volume (F ∩ s.region) ≠ ∞ := measure_ne_top_of_subset inter_subset_right s.finite_area
  have finE : volume (E ∩ s.region) ≠ ∞ := measure_ne_top_of_subset inter_subset_right s.finite_area
  have finW : volume (Eᶜ ∩ s.region) ≠ ∞ := measure_ne_top_of_subset inter_subset_right s.finite_area
  have cap : volume (s.domino.failing E) ≤ volume (F ∩ s.region) := by
    apply measure_mono_ae
    filter_upwards [cov,s.domino_region_ae] with p hc hs
    exact fun hp => ⟨hc hp,Eq.mp hs (s.domino_failing_subset E hp)⟩
  have congr (A : Set ProductPlane) : volume (A ∩ s.domino.region) = volume (A ∩ s.region) :=
    measure_congr (Filter.EventuallyEq.rfl.inter s.domino_region_ae)
  have hb := s.domino.color_supply E hE
  rw [congr E] at hb
  have hw := s.domino.color_supply Eᶜ hE.compl
  have same : s.domino.failing Eᶜ = s.domino.failing E := by
    ext p; simp only [Pairs.LeafSquare.failing,mem_setOf_eq,mem_compl_iff]; tauto
  rw [same,congr Eᶜ] at hw
  have bb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,finE⟩) (hb.trans (add_le_add_left cap _))
  have ww := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,finW⟩) (hw.trans (add_le_add_left cap _))
  change (ENNReal.ofReal (s.side^2/2)).toReal ≤ _ at bb ww
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add fin finE] at bb
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add fin finW] at ww
  change s.side^2/2 ≤ volume.real (F ∩ s.region) + volume.real (E ∩ s.region) at bb
  change s.side^2/2 ≤ volume.real (F ∩ s.region) + volume.real (Eᶜ ∩ s.region) at ww
  have total := measureReal_inter_add_sdiff (μ := volume) (s := s.region) hE s.finite_area
  rw [inter_comm s.region E,Set.sdiff_eq,inter_comm s.region Eᶜ,s.area] at total
  dsimp only
  have hs := sq_pos_of_pos s.pos
  refine ⟨div_nonneg measureReal_nonneg hs.le,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    simp only [sub_mul,div_mul_cancel₀ _ hs.ne']
    linarith
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    simp only [sub_mul,div_mul_cancel₀ _ hs.ne',one_mul]
    linarith

theorem bad_le_global_failure (E F : Set ProductPlane) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (n : ℕ) (s : SquareCell) (cov : coversFailed E F n s) :
    bad (fractions E n s) ≤ 4 * (volume.real (F ∩ s.region)/s.side^2) := by
  rw [← average_fractions F hF n s]
  apply bad_of_failed_pairs
  induction n generalizing s with
  | zero => exact normalized_local E F hE s cov
  | succ n ih => exact fun i => ih (s.child i) (cov i)

end Bressan.Repair
