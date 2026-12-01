import Superexponential.Smoothing.Base
import Superexponential.Smoothing.Repair

/-! # Dyadic squares and terminal mixing in the periodic Euclidean lift

Adapted from `lean/Bressan/RepairLift.lean`,
in the formalization of the earlier papers in this repository.
-/

noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped symmDiff

/-- Half-open mesh square on the actual Euclidean covering plane. -/
def liftSquare (h : ℝ) (i : Fin 2 → ℤ) : Set Plane :=
  {x | ∀ k, x k ∈ Ico (i k * h) (i k * h + h)}

theorem liftSquare_cover (p : Plane) {h : ℝ} (hh : 0 < h) :
    ∃ i, p ∈ liftSquare h i := by
  refine ⟨fun k => ⌊p k/h⌋, fun k => ⟨(le_div_iff₀ hh).mp (Int.floor_le _), ?_⟩⟩
  have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (p k/h))
  linarith

theorem liftSquare_subset_ball {h : ℝ} (hh : 0 < h) {i : Fin 2 → ℤ}
    {p : Plane} (hp : p ∈ liftSquare h i) : liftSquare h i ⊆ Metric.ball p (2*h) := by
  intro q hq
  have coord (k : Fin 2) : |q k - p k| ≤ h :=
    abs_le.mpr ⟨by linarith [(hq k).1,(hp k).2], by linarith [(hq k).2,(hp k).1]⟩
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply (Real.sqrt_lt' (by positivity)).2
  change |q 0-p 0|^2 + |q 1-p 1|^2 < _
  nlinarith [sq_le_sq' (by linarith [abs_nonneg (q 0-p 0)]) (coord 0),
    sq_le_sq' (by linarith [abs_nonneg (q 1-p 1)]) (coord 1), sq_pos_of_pos hh]

/-- The exact terminal predicate used by the project. No periodicity is needed
for this implication from the mesh test, so it applies to periodic lifted colors. -/
theorem mixed_of_lift_grid (A : Set Plane) {h : ℝ} (hh : 0 < h)
    (hg : ∀ i, h^2/16 ≤ volume.real (liftSquare h i ∩ A) ∧
               h^2/16 ≤ volume.real (liftSquare h i \ A)) :
    mixed A fraction (2*h) := by
  intro p
  obtain ⟨i,hi⟩ := liftSquare_cover p hh
  let D := Metric.ball p (2*h)
  have sub : liftSquare h i ⊆ D := liftSquare_subset_ball hh hi
  have vol : volume.real D = (2*h)^2 * Real.pi := by
    unfold D Measure.real
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_nonneg]
  have scale : fraction * volume.real D = h^2/16 := by
    rw [vol]
    unfold fraction
    field_simp [Real.pi_ne_zero]
    ring
  change fraction * volume.real D ≤ _ ∧ fraction * volume.real D ≤ _
  rw [scale]
  exact ⟨(hg i).1.trans (measureReal_mono (inter_subset_inter sub Subset.rfl)
             (measure_ne_top_of_subset inter_subset_left measure_ball_ne_top)),
         (hg i).2.trans (measureReal_mono (sdiff_subset_sdiff_left sub)
             (measure_ne_top_of_subset sdiff_subset measure_ball_ne_top))⟩

end Superexponential.Smoothing.Repair
