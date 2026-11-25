import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Transfer spatial marginal domination at the individual column events to
the row phase used in the particle induction. Columns may be inspected at
different times. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory

theorem fract_on_row {y side : ℝ} (hs : 0 < side) (k : ℤ)
    (hy : y ∈ Ico ((k:ℝ)*side) (((k:ℝ)+1)*side)) :
    Int.fract (y/side) = (y-(k:ℝ)*side)/side := by
  have h0 : 0 ≤ (y-(k:ℝ)*side)/side := div_nonneg (sub_nonneg.mpr hy.1) hs.le
  have h1 : (y-(k:ℝ)*side)/side < 1 := (div_lt_iff₀ hs).mpr (by linarith [hy.2])
  calc
    Int.fract (y/side) = Int.fract ((y-(k:ℝ)*side)/side + k) := by
      congr 1; field_simp; ring
    _ = _ := by rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0,h1⟩]

/-- Restriction to one horizontal row contributes at most side times the
Lebesgue measure of the set of normalized phases. -/
theorem row_phase_volume_le {side : ℝ} (hs : 0 < side) (k : ℤ) (s : Set ℝ) :
    volume {y : ℝ | y ∈ Ico ((k:ℝ)*side) (((k:ℝ)+1)*side) ∧ Int.fract (y/side) ∈ s}
      ≤ ENNReal.ofReal side * volume s := by
  let sh : ℝ → ℝ := fun y => y + (-((k:ℝ)*side))
  let sc : ℝ → ℝ := fun y => y * side⁻¹
  have hsub : {y : ℝ | y ∈ Ico ((k:ℝ)*side) (((k:ℝ)+1)*side) ∧ Int.fract (y/side) ∈ s}
      ⊆ sh ⁻¹' (sc ⁻¹' s) := by
    rintro y ⟨hy,h⟩
    rw [fract_on_row hs k hy] at h
    simpa [sh,sc,div_eq_mul_inv,sub_eq_add_neg] using h
  calc
    _ ≤ volume (sh ⁻¹' (sc ⁻¹' s)) := measure_mono hsub
    _ = volume (sc ⁻¹' s) := measure_preimage_add_right _ _ _
    _ = _ := by
      rw [show volume (sc ⁻¹' s) = _ from Real.volume_preimage_mul_right (inv_ne_zero hs.ne') s]
      simp [abs_of_pos hs]

/-- Physical rectangle at a particular column event. The event map may vary
from one rectangle to the next. -/
structure RowCell where
  left : ℝ
  width : ℝ
  side : ℝ
  row : ℤ
  width_nonneg : 0 ≤ width
  side_pos : 0 < side

def RowCell.region (c : RowCell) : Set (ℝ × ℝ) :=
  Ico c.left (c.left+c.width) ×ˢ Ico ((c.row:ℝ)*c.side) (((c.row:ℝ)+1)*c.side)

def RowCell.phase (c : RowCell) (z : ℝ × ℝ) : ℝ := Int.fract (z.2/c.side)

theorem RowCell.phase_measure_le (c : RowCell) (s : Set ℝ) :
    volume (c.region ∩ c.phase ⁻¹' s) ≤ ENNReal.ofReal (c.width*c.side) * volume s := by
  have eq : c.region ∩ c.phase ⁻¹' s =
      Ico c.left (c.left+c.width) ×ˢ {y : ℝ | y ∈ Ico ((c.row:ℝ)*c.side)
        (((c.row:ℝ)+1)*c.side) ∧ Int.fract (y/c.side) ∈ s} := by
    ext z
    change ((_ ∧ _) ∧ _) ↔ _ ∧ _ ∧ _
    tauto
  rw [eq]
  change (volume.prod volume) _ ≤ _
  rw [Measure.prod_prod, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_mul c.width_nonneg,
    mul_assoc]
  gcongr; exact row_phase_volume_le c.side_pos c.row s

/-- If each label is seen inside one of the event rectangles, its phase
distribution is dominated by Lebesgue measure whenever the physical areas
of these rectangles sum to at most one. The maps at different sites may
be unrelated; each one only needs its own spatial marginal bound. -/
theorem phase_domination_of_row_cells {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (cell : ι → RowCell) (pos : ι → α → ℝ × ℝ)
    (phase : α → ℝ) (hphase : AEMeasurable phase μ)
    (hm : ∀ i, AEMeasurable (pos i) μ) (hpos : ∀ i, μ.map (pos i) ≤ volume)
    (hcover : ∀ a, ∃ i, pos i a ∈ (cell i).region ∧ phase a = (cell i).phase (pos i a))
    (hbudget : ∑ i, ENNReal.ofReal ((cell i).width*(cell i).side) ≤ 1) :
    μ.map phase ≤ volume := by
  classical
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply_of_aemeasurable hphase hs]
  let traced i := pos i ⁻¹' ((cell i).region ∩ (cell i).phase ⁻¹' s)
  have hsub : phase ⁻¹' s ⊆ ⋃ i, traced i := by
    intro a ha
    rcases hcover a with ⟨i,hi,eq⟩
    exact mem_iUnion.mpr ⟨i,hi,(show (cell i).phase (pos i a) ∈ s by rw [← eq]; exact ha)⟩
  have hone (i : ι) : μ (traced i) ≤ ENNReal.ofReal ((cell i).width*(cell i).side)*volume s := by
    have hmeas : MeasurableSet ((cell i).region ∩ (cell i).phase ⁻¹' s) := by
      apply MeasurableSet.inter (measurableSet_Ico.prod measurableSet_Ico)
      apply hs.preimage
      unfold RowCell.phase
      fun_prop
    change μ (pos i ⁻¹' _) ≤ _
    rw [← Measure.map_apply_of_aemeasurable (hm i) hmeas]
    exact (hpos i _).trans ((cell i).phase_measure_le s)
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_iUnion_fintype_le μ traced
    _ ≤ ∑ i, _ := Finset.sum_le_sum (fun i _ => hone i)
    _ = _ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * volume s := by gcongr
    _ = _ := one_mul _

end Bressan.Pairs
