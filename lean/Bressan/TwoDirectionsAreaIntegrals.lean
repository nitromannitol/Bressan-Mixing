import Bressan.TwoDirectionsAreaIntegralGraphs
import Bressan.TwoDirectionsAreaIntegralsMap

/-! # The three integrals of a pair of crossing ramps -/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace Bressan.TwoDirections

private lemma rowDecision_integral {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K F) (ha : Antitone F) (hint : Integrable (deriv F)) :
    Integrable (partialV (rowDecision η F)) ∧
      (∫ p, partialV (rowDecision η F) p) = -(∫ v, deriv F v) := by
  obtain ⟨hr,hR⟩ := integral_deriv_ramp hη
  obtain ⟨h,he⟩ := integral_crossingCoords_product hf (LipschitzWith.const (0 : ℝ)) ha
    monotone_const hr hint.neg
  simp only [deriv_const,mul_zero,sub_zero,one_mul,Pi.neg_apply,mul_neg,integral_neg,hR] at h he
  have hV : partialV (rowDecision η F) =ᵐ[volume] fun p => -(deriv (ramp η) (p.1-F p.2) * deriv F p.2) :=
    (ae_partial_rowDecision hη hf).mono (fun _ h => h.2)
  exact ⟨h.congr hV.symm,(integral_congr_ae hV).trans (by simpa only [integral_neg] using he)⟩

private lemma colDecision_integral {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K G) (hm : Monotone G) (hint : Integrable (deriv G)) :
    Integrable (fun p => -partialU (colDecision η G) p) ∧
      (∫ p, -partialU (colDecision η G) p) = ∫ u, deriv G u := by
  obtain ⟨hr,hR⟩ := integral_deriv_ramp hη
  obtain ⟨h,he⟩ := integral_crossingCoords_product (LipschitzWith.const (0 : ℝ)) hg
    antitone_const hm hint hr
  simp only [deriv_const,zero_mul,sub_zero,one_mul,hR,mul_one] at h he
  have hU : (fun p => -partialU (colDecision η G) p) =ᵐ[volume]
      (fun p => deriv G p.1 * deriv (ramp η) (p.2-G p.1)) := by
    filter_upwards [ae_partial_colDecision hη hg] with p hp
    rw [hp.1,neg_neg,mul_comm]
  exact ⟨h.congr hU.symm,(integral_congr_ae hU).trans he⟩

private lemma jacobianDecision_integral {η : ℝ} (hη : 0 < η) {F G : ℝ → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K F) (hg : LipschitzWith L G) (ha : Antitone F) (hm : Monotone G) :
    Integrable (jacobianDensity (rowDecision η F) (colDecision η G)) ∧
      (∫ p, jacobianDensity (rowDecision η F) (colDecision η G) p) = 1 := by
  obtain ⟨hr,hR⟩ := integral_deriv_ramp hη
  obtain ⟨h,he⟩ := integral_crossingCoords_product hf hg ha hm hr hr
  rw [hR,one_mul] at he
  have hJ : jacobianDensity (rowDecision η F) (colDecision η G) =ᵐ[volume]
      fun p => (1-deriv F p.2 * deriv G p.1) * (deriv (ramp η) (p.1-F p.2)*deriv (ramp η) (p.2-G p.1)) := by
    filter_upwards [ae_partial_rowDecision hη hf,ae_partial_colDecision hη hg] with p hp hq
    rw [jacobianDensity,hp.1,hp.2,hq.1,hq.2]
    ring
  exact ⟨h.congr hJ.symm,(integral_congr_ae hJ).trans he⟩

private lemma ae_partial_weighted_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i, ∃ K, LipschitzWith K (f i)) :
    ∀ᵐ p, partialU (fun z => ∑ i, c i * f i z) p = (∑ i, c i * partialU (f i) p) ∧
      partialV (fun z => ∑ i, c i * f i z) p = ∑ i, c i * partialV (f i) p := by
  have h : ∀ᵐ p, ∀ i, DifferentiableAt ℝ (f i) p := ae_all_iff.mpr (fun i =>
    (hf i).elim (fun _ hi => hi.ae_differentiableAt (μ := volume)))
  filter_upwards [h] with p hp
  have hd : fderiv ℝ (fun z => ∑ i, c i * f i z) p = ∑ i, c i • fderiv ℝ (f i) p :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hp i).hasFDerivAt.const_smul (c i))).fderiv
  simp [partialU,partialV,hd]

private lemma integral_weighted_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]
    (c : ι → ℝ) {f : ι → X → ℝ} (hint : ∀ i, Integrable (f i) μ) {g : X → ℝ}
    (heq : g =ᵐ[μ] fun p => ∑ i, c i * f i p) :
    Integrable g μ ∧ (∫ p, g p ∂μ) = ∑ i, c i * ∫ p, f i p ∂μ := by
  have h i := (hint i).const_mul (c i)
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => h i)).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_finsetSum _ (fun i _ => h i)]
  simp only [integral_const_mul]

namespace PlaneWord

/-- Equation (10) for arbitrary centers of the crossing ramps. -/
theorem crossing_ramp_integrals (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers) :
    let a := w.verticalRamp η W
    let b := w.horizontalRamp η U
    (∃ C : ℝ≥0, LipschitzWith C a ∧ LipschitzWith C b) ∧
      (∀ z, a z ∈ Icc 0 w.verticalMass ∧ b z ∈ Icc 0 w.horizontalMass) ∧
      (∀ᵐ z, 0 ≤ partialU a z ∧ 0 ≤ partialV a z ∧ partialU b z ≤ 0 ∧ 0 ≤ partialV b z) ∧
      Integrable (partialV a) ∧ Integrable (fun z => -partialU b z) ∧
      Integrable (jacobianDensity a b) ∧
      (∫ z, partialV a z) = (∑ i, ∑ j, |w[i].vertJump| * w.rowCoeff i j) ∧
      (∫ z, -partialU b z) = (∑ j, ∑ i, |w[j].horizJump| * w.colCoeff j i) ∧
      (∫ z, jacobianDensity a b z) = w.verticalMass * w.horizontalMass := by
  let F := w.rowGraph η W
  let G := w.colGraph η U
  let c := fun i : Fin w.length => |w[i].vertJump|
  let d := fun j : Fin w.length => |w[j].horizJump|
  let A := fun i => rowDecision η (F i)
  let B := fun j => colDecision η (G j)
  let a := w.verticalRamp η W
  let b := w.horizontalRamp η U
  choose K hF using w.rowGraph_lipschitz hη W
  choose L hG using w.colGraph_lipschitz hη U
  have ha i : Antitone (F i) := w.rowGraph_antitone hη W i
  have hm j : Monotone (G j) := w.colGraph_monotone hη U j
  have hA i : ∃ K, LipschitzWith K (A i) := rowDecision_lipschitz hη (hF i)
  have hB j : ∃ K, LipschitzWith K (B j) := colDecision_lipschitz hη (hG j)
  obtain ⟨K₁,H₁⟩ := exists_lipschitz_weighted_sum Finset.univ c hA
  obtain ⟨K₂,H₂⟩ := exists_lipschitz_weighted_sum Finset.univ d hB
  have H := ae_partial_weighted_sum c hA
  have H' := ae_partial_weighted_sum d hB
  have hI i : Integrable (partialV (A i)) ∧ (∫ z, partialV (A i) z) = ∑ j, w.rowCoeff i j := by
    obtain ⟨h,he⟩ := w.integral_deriv_rowGraph hη W i
    obtain ⟨hi,hi'⟩ := rowDecision_integral hη (hF i) (ha i) h
    exact ⟨hi,by simpa only [he,neg_neg] using hi'⟩
  have hI' j : Integrable (fun z => -partialU (B j) z) ∧ (∫ z, -partialU (B j) z) = ∑ i, w.colCoeff j i := by
    obtain ⟨h,he⟩ := w.integral_deriv_colGraph hη U j
    obtain ⟨hi,hi'⟩ := colDecision_integral hη (hG j) (hm j) h
    exact ⟨hi,hi'.trans he⟩
  have hJ i j : Integrable (jacobianDensity (A i) (B j)) ∧ (∫ z, jacobianDensity (A i) (B j) z) = 1 :=
    jacobianDecision_integral hη (hF i) (hG j) (ha i) (hm j)
  obtain ⟨hi,he⟩ := integral_weighted_sum c (fun i => (hI i).1) (H.mono (fun _ h => h.2))
  have negsum : (fun z => -partialU b z) =ᵐ[volume] fun z => ∑ j, d j * (-partialU (B j) z) := by
    filter_upwards [H'] with z hz
    change -(partialU (fun p => ∑ j, d j*B j p) z) = _
    rw [hz.1]
    simp only [mul_neg,Finset.sum_neg_distrib]
  obtain ⟨hi',he'⟩ := integral_weighted_sum d (fun j => (hI' j).1) negsum
  have jacsum : jacobianDensity a b =ᵐ[volume] fun z => ∑ i, c i * ∑ j, d j * jacobianDensity (A i) (B j) z := by
    filter_upwards [H,H'] with z h h'
    change partialU (fun p => ∑ i, c i*A i p) z * partialV (fun p => ∑ j, d j*B j p) z -
      partialV (fun p => ∑ i, c i*A i p) z * partialU (fun p => ∑ j, d j*B j p) z = _
    rw [h.1,h.2,h'.1,h'.2,Finset.sum_mul,Finset.sum_mul]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold jacobianDensity
    ring
  have hInner i := integral_weighted_sum d (fun j => (hJ i j).1) (Filter.EventuallyEq.refl _ _)
  obtain ⟨hj,hej⟩ := integral_weighted_sum c (fun i => (hInner i).1) jacsum
  refine ⟨⟨max K₁ K₂,H₁.weaken (le_max_left _ _),H₂.weaken (le_max_right _ _)⟩,
    (fun z => ⟨w.verticalRamp_mem η W z,w.horizontalRamp_mem η U z⟩), ?_,hi,hi',hj, ?_, ?_, ?_⟩
  · have hRows := ae_all_iff.mpr (fun i => ae_partial_rowDecision hη (hF i))
    have hCols := ae_all_iff.mpr (fun j => ae_partial_colDecision hη (hG j))
    filter_upwards [H,H',hRows,hCols] with z h h' hr hs
    change 0 ≤ partialU (fun p => ∑ i, c i*A i p) z ∧ 0 ≤ partialV (fun p => ∑ i, c i*A i p) z ∧
      partialU (fun p => ∑ j, d j*B j p) z ≤ 0 ∧ 0 ≤ partialV (fun p => ∑ j, d j*B j p) z
    rw [h.1,h.2,h'.1,h'.2]
    have hd (x : ℝ) := (ramp_mono hη).deriv_nonneg (x := x)
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) ?_),
      Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) ?_),
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ?_),
      Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) ?_)⟩
    · exact (hr i).1.symm ▸ hd _
    · exact (hr i).2.symm ▸ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hd _) (ha i).deriv_nonpos)
    · exact (hs j).1.symm ▸ neg_nonpos.mpr (mul_nonneg (hd _) (hm j).deriv_nonneg)
    · exact (hs j).2.symm ▸ hd _
  · exact he.trans (by simp only [(hI _).2,Finset.mul_sum,c])
  · exact he'.trans (by simp only [(hI' _).2,Finset.mul_sum,d])
  · exact hej.trans (by simp only [(hInner _).2,(hJ _ _).2,mul_one,← Finset.sum_mul,verticalMass,horizontalMass,c,d])

end PlaneWord
end Bressan.TwoDirections
