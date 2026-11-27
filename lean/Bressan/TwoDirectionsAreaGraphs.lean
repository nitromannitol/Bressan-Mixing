import Bressan.TwoDirectionsAreaPlaneDefs

/-! # Monotonicity and bounds for the crossing graphs -/

noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Bressan.TwoDirections

theorem ramp_mem (η x : ℝ) : ramp η x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem ramp_mono {η : ℝ} (hη : 0 < η) : Monotone (ramp η) :=
  fun _ _ h => min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right h hη.le))

theorem ramp_of_nonpos {η x : ℝ} (hη : 0 < η) (hx : x ≤ 0) : ramp η x = 0 := by
  simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg hx hη.le)]

theorem ramp_eq_one {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) : ramp η x = 1 :=
  min_eq_left ((one_le_div hη).mpr hx |>.trans (le_max_right _ _))

theorem ramp_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith (Real.toNNReal η⁻¹) (ramp η) := by
  have h : LipschitzWith (Real.toNNReal η⁻¹) (fun x : ℝ => x / η) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.toNNReal_of_nonneg (inv_nonneg.mpr hη.le)]
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hη, div_eq_inv_mul]
    exact le_rfl
  exact (h.const_max 0).const_min 1

namespace PlaneWord

theorem verticalMass_nonneg (w : PlaneWord) : 0 ≤ w.verticalMass :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem horizontalMass_nonneg (w : PlaneWord) : 0 ≤ w.horizontalMass :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Each coefficient in (6) lies between zero and twice its jump size. -/
theorem rowCoeff_mem (w : PlaneWord) (i j : Fin w.length) :
    w.rowCoeff i j ∈ Icc 0 (2 * |w[j].horizJump|) := by
  unfold rowCoeff
  split_ifs <;> constructor <;> linarith [neg_abs_le w[j].horizJump,
    le_abs_self w[j].horizJump,abs_nonneg w[j].horizJump]

theorem colCoeff_mem (w : PlaneWord) (j i : Fin w.length) :
    w.colCoeff j i ∈ Icc 0 (2 * |w[i].vertJump|) := by
  unfold colCoeff
  split_ifs <;> constructor <;> linarith [neg_abs_le w[i].vertJump,
    le_abs_self w[i].vertJump,abs_nonneg w[i].vertJump]

theorem rowGraph_antitone (w : PlaneWord) {η : ℝ} (hη : 0 < η) (W : w.Centers)
    (i : Fin w.length) : Antitone (w.rowGraph η W i) := by
  intro x y hxy
  apply sub_le_sub_left
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (ramp_mono hη (by linarith)) (w.rowCoeff_mem i j).1)

theorem colGraph_monotone (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U : w.Centers)
    (j : Fin w.length) : Monotone (w.colGraph η U j) := by
  intro x y hxy
  apply add_le_add_right
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (ramp_mono hη (by linarith)) (w.colCoeff_mem j i).1)

theorem verticalRamp_mem (w : PlaneWord) (η : ℝ) (W : w.Centers) (z : ℝ × ℝ) :
    w.verticalRamp η W z ∈ Icc 0 w.verticalMass :=
  ⟨Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (ramp_mem _ _).1),
    Finset.sum_le_sum (fun _ _ => mul_le_of_le_one_right (abs_nonneg _) (ramp_mem _ _).2)⟩

theorem horizontalRamp_mem (w : PlaneWord) (η : ℝ) (U : w.Centers) (z : ℝ × ℝ) :
    w.horizontalRamp η U z ∈ Icc 0 w.horizontalMass :=
  ⟨Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (ramp_mem _ _).1),
    Finset.sum_le_sum (fun _ _ => mul_le_of_le_one_right (abs_nonneg _) (ramp_mem _ _).2)⟩

theorem horizontalRamp_monotone (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U : w.Centers) (u : ℝ) :
    Monotone (fun v => w.horizontalRamp η U (u,v)) := by
  intro v t h
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (ramp_mono hη (sub_le_sub_right h _)) (abs_nonneg _))

theorem weighted_rowCoeff_le (w : PlaneWord) :
    (∑ i, ∑ j, |w[i].vertJump| * w.rowCoeff i j) ≤ 2*w.verticalMass*w.horizontalMass := by
  calc _ ≤ ∑ i : Fin w.length, ∑ j : Fin w.length, |w[i].vertJump| * (2*|w[j].horizJump|) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (w.rowCoeff_mem i j).2 (abs_nonneg _)))
       _ = _ := by
         simp only [← Finset.mul_sum, ← Finset.sum_mul, verticalMass, horizontalMass]
         ring

theorem weighted_colCoeff_le (w : PlaneWord) :
    (∑ j, ∑ i, |w[j].horizJump| * w.colCoeff j i) ≤ 2*w.verticalMass*w.horizontalMass := by
  calc _ ≤ ∑ j : Fin w.length, ∑ i : Fin w.length, |w[j].horizJump| * (2*|w[i].vertJump|) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (w.colCoeff_mem j i).2 (abs_nonneg _)))
       _ = _ := by
         simp only [← Finset.mul_sum, ← Finset.sum_mul, verticalMass, horizontalMass]
         ring

end PlaneWord
end Bressan.TwoDirections
