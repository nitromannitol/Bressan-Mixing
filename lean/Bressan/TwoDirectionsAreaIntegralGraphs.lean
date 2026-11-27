import Bressan.TwoDirectionsAreaGraphs

/-! # Derivative integrals of the crossing graphs -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace Bressan.TwoDirections

/-- A Lipschitz function that is constant on both tails has integrable derivative. Its integral is
its value on the right tail minus its value on the left tail. -/
lemma integral_deriv_of_constant_tails {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {l r a b : ℝ} (hlr : l ≤ r) (hl : ∀ x ≤ l, f x = a) (hr : ∀ x ≥ r, f x = b) :
    Integrable (deriv f) ∧ (∫ x, deriv f x) = b-a := by
  have hz (x : ℝ) (hx : x ∉ Icc l r) : deriv f x = 0 := by
    rcases lt_or_ge x l with hx' | hx'
    · have heq : f =ᶠ[𝓝 x] fun _ => a := by
        filter_upwards [Iio_mem_nhds hx'] with y hy using hl y (le_of_lt hy)
      simpa using heq.deriv_eq
    · have hx'' : r < x := lt_of_not_ge (fun h => hx ⟨hx',h⟩)
      have heq : f =ᶠ[𝓝 x] fun _ => b := by
        filter_upwards [Ioi_mem_nhds hx''] with y hy using hr y (le_of_lt hy)
      simpa using heq.deriv_eq
  have hac := hf.lipschitzOnWith.absolutelyContinuousOnInterval (a := l) (b := r)
  refine ⟨(integrableOn_iff_integrable_of_support_subset (s := Icc l r)
    (fun x hx => by_contra fun hn => hx (hz x hn))).mp ?_, ?_⟩
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hac.intervalIntegrable_deriv.1
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlr,hac.integral_deriv_eq_sub,hr r le_rfl,hl l le_rfl]

lemma integral_deriv_ramp {η : ℝ} (hη : 0 < η) :
    Integrable (deriv (ramp η)) ∧ (∫ x, deriv (ramp η) x) = 1 := by
  simpa using integral_deriv_of_constant_tails (ramp_lipschitz hη) hη.le
    (fun _ => ramp_of_nonpos hη) (fun _ => ramp_eq_one hη)

/-- A finite weighted sum of Lipschitz functions is Lipschitz. -/
lemma exists_lipschitz_weighted_sum {X ι : Type*} [PseudoMetricSpace X]
    (s : Finset ι) (c : ι → ℝ) {f : ι → X → ℝ} (hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => ∑ i ∈ s, c i * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K,hK⟩ := hf i
    obtain ⟨L,hL⟩ := ih
    let A := (c i) • ContinuousLinearMap.id ℝ ℝ
    have hfd := (A.lipschitz.comp hK).add hL
    exact ⟨_,by simpa [Finset.sum_insert hi, A, Function.comp_def] using hfd⟩

private lemma lipschitz_shift_ramp {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : ℝ => ramp η (x-c)) :=
  ⟨_,(ramp_lipschitz hη).comp (LipschitzWith.id.sub (LipschitzWith.const c))⟩

namespace PlaneWord

lemma rowGraph_lipschitz (w : PlaneWord) {η : ℝ} (hη : 0 < η) (W : w.Centers) (i : Fin w.length) :
    ∃ K : ℝ≥0, LipschitzWith K (w.rowGraph η W i) := by
  obtain ⟨K,hK⟩ := exists_lipschitz_weighted_sum Finset.univ (w.rowCoeff i)
    (fun j => lipschitz_shift_ramp hη (W i j))
  exact ⟨_,(LipschitzWith.const w[i].cut).sub hK⟩

lemma colGraph_lipschitz (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U : w.Centers) (j : Fin w.length) :
    ∃ K : ℝ≥0, LipschitzWith K (w.colGraph η U j) := by
  obtain ⟨K,hK⟩ := exists_lipschitz_weighted_sum Finset.univ (w.colCoeff j)
    (fun i => lipschitz_shift_ramp hη (U i j))
  exact ⟨_,(LipschitzWith.const w[j].cut).add hK⟩

private lemma centers_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ ∑ j, |v j| := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

lemma integral_deriv_rowGraph (w : PlaneWord) {η : ℝ} (hη : 0 < η) (W : w.Centers) (i : Fin w.length) :
    Integrable (deriv (w.rowGraph η W i)) ∧
      (∫ x, deriv (w.rowGraph η W i) x) = -(∑ j, w.rowCoeff i j) := by
  let M := ∑ j, |W i j|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨K,hK⟩ := w.rowGraph_lipschitz hη W i
  have hl (x : ℝ) (hx : x ≤ -M) : w.rowGraph η W i x = w[i].cut := by
    have h (j) : ramp η (x - W i j) = 0 := ramp_of_nonpos hη (by
      linarith [show |W i j| ≤ M from centers_le_sum_abs _ j,neg_abs_le (W i j)])
    simp [rowGraph,h]
  have hr (x : ℝ) (hx : M+η ≤ x) : w.rowGraph η W i x = w[i].cut - ∑ j, w.rowCoeff i j := by
    have h (j) : ramp η (x - W i j) = 1 := ramp_eq_one hη (by
      linarith [show |W i j| ≤ M from centers_le_sum_abs _ j,le_abs_self (W i j)])
    simp [rowGraph,h]
  simpa using integral_deriv_of_constant_tails hK (by linarith : -M ≤ M+η) hl hr

lemma integral_deriv_colGraph (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U : w.Centers) (j : Fin w.length) :
    Integrable (deriv (w.colGraph η U j)) ∧
      (∫ x, deriv (w.colGraph η U j) x) = ∑ i, w.colCoeff j i := by
  let M := ∑ i, |U i j|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨K,hK⟩ := w.colGraph_lipschitz hη U j
  have hl (x : ℝ) (hx : x ≤ -M) : w.colGraph η U j x = w[j].cut := by
    have h (i) : ramp η (x - U i j) = 0 := ramp_of_nonpos hη (by
      linarith [show |U i j| ≤ M from centers_le_sum_abs (fun i => U i j) i,neg_abs_le (U i j)])
    simp [colGraph,h]
  have hr (x : ℝ) (hx : M+η ≤ x) : w.colGraph η U j x = w[j].cut + ∑ i, w.colCoeff j i := by
    have h (i) : ramp η (x - U i j) = 1 := ramp_eq_one hη (by
      linarith [show |U i j| ≤ M from centers_le_sum_abs (fun i => U i j) i,le_abs_self (U i j)])
    simp [colGraph,h]
  simpa using integral_deriv_of_constant_tails hK (by linarith : -M ≤ M+η) hl hr

end PlaneWord
end Bressan.TwoDirections
