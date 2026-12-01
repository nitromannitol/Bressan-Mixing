import Superexponential.Smoothing.TorusArea
import Superexponential.Torus

/-!
# Areas of periodic sets in translated cells and in disks

A `ℤ²`-periodic set of the plane that is the lift `project ⁻¹' T` of a measurable set `T` of the
torus has area `volume T` in every translate of the unit cell, and area at most `4 volume T` in a
disk of radius at most one, which is covered by four translates of the unit cell.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

/-- The translate `q + [0, 1)²` of the unit cell. -/
def cellAt (q : Plane) : Set Plane := {x | x - q ∈ unitCell}

theorem project_add (x q : Plane) : project (x + q) = project x + project q := by
  simp [project]

/-- The lift of a measurable set of the torus has area `volume T` in every translate of the unit
cell. -/
theorem volume_lift_inter_cellAt {T : Set TwoTorus} (hT : MeasurableSet T) (q : Plane) :
    volume (project ⁻¹' T ∩ cellAt q) = volume T := by
  have e : (fun x : Plane => x + q) ⁻¹' (project ⁻¹' T ∩ cellAt q) =
      project ⁻¹' ((fun z : TwoTorus => z + project q) ⁻¹' T) ∩ unitCell := by
    ext x
    simp [cellAt, project_add]
  rw [← measure_preimage_add_right volume q, e]
  have hm : MeasurableSet ((fun z : TwoTorus => z + project q) ⁻¹' T) :=
    (measurable_add_const _) hT
  refine (Smoothing.TorusArea.cell_volume hm).trans ?_
  have mp : MeasurePreserving (fun z : TwoTorus => z + project q) volume volume :=
    (measurePreserving_add_right (volume : Measure UnitAddCircle) (project q).1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle) (project q).2)
  exact mp.measure_preimage hT.nullMeasurableSet

/-- The center `p` moved by `(a, b)`. -/
def shiftedCenter (p : Plane) (a b : ℝ) : Plane := p + WithLp.toLp 2 ![a, b]

theorem mem_cellAt_shiftedCenter {p x : Plane} {a b : ℝ} :
    x ∈ cellAt (shiftedCenter p a b) ↔
      x 0 - p 0 - a ∈ Ico (0 : ℝ) 1 ∧ x 1 - p 1 - b ∈ Ico (0 : ℝ) 1 := by
  change (∀ i : Fin 2, (x - (p + WithLp.toLp 2 ![a, b])) i ∈ Ico (0 : ℝ) 1) ↔ _
  constructor
  · intro h
    simpa [sub_sub] using And.intro (h 0) (h 1)
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [sub_sub] using h0
    · simpa [sub_sub] using h1

theorem ball_subset_cells (p : Plane) {r : ℝ} (hr : r ≤ 1) :
    Metric.ball p r ⊆ (cellAt (shiftedCenter p (-1) (-1)) ∪ cellAt (shiftedCenter p 0 (-1))) ∪
      (cellAt (shiftedCenter p (-1) 0) ∪ cellAt (shiftedCenter p 0 0)) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - p 0| < 1 := by
    have := PiLp.norm_apply_le (x - p) 0
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply] at this
    linarith
  have h1 : |x 1 - p 1| < 1 := by
    have := PiLp.norm_apply_le (x - p) 1
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply] at this
    linarith
  rw [abs_lt] at h0 h1
  by_cases c0 : x 0 < p 0 <;> by_cases c1 : x 1 < p 1
  · refine Or.inl (Or.inl ?_)
    rw [mem_cellAt_shiftedCenter]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · refine Or.inr (Or.inl ?_)
    rw [mem_cellAt_shiftedCenter]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · refine Or.inl (Or.inr ?_)
    rw [mem_cellAt_shiftedCenter]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · refine Or.inr (Or.inr ?_)
    rw [mem_cellAt_shiftedCenter]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A disk of radius at most one meets the lift of a measurable set `T` of the torus in an area at
most `4 volume T`. -/
theorem volume_ball_inter_lift_le {T : Set TwoTorus} (hT : MeasurableSet T) (p : Plane) {r : ℝ}
    (hr : r ≤ 1) : volume (Metric.ball p r ∩ project ⁻¹' T) ≤ 4 * volume T := by
  have sub : Metric.ball p r ∩ project ⁻¹' T ⊆
      ((project ⁻¹' T ∩ cellAt (shiftedCenter p (-1) (-1)) ∪
        project ⁻¹' T ∩ cellAt (shiftedCenter p 0 (-1))) ∪
      (project ⁻¹' T ∩ cellAt (shiftedCenter p (-1) 0) ∪
        project ⁻¹' T ∩ cellAt (shiftedCenter p 0 0))) := by
    rintro x ⟨hx, hxT⟩
    rcases ball_subset_cells p hr hx with (h | h) | (h | h)
    · exact Or.inl (Or.inl ⟨hxT, h⟩)
    · exact Or.inl (Or.inr ⟨hxT, h⟩)
    · exact Or.inr (Or.inl ⟨hxT, h⟩)
    · exact Or.inr (Or.inr ⟨hxT, h⟩)
  refine (measure_mono sub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  simp only [volume_lift_inter_cellAt hT]
  have : (4 : ENNReal) * volume T = volume T + volume T + (volume T + volume T) := by
    ring
  rw [this]

end Superexponential
