import Bressan.TwoDirectionsIncrementsDefs

/-! # The four orientations of the increment estimate -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Bressan.TwoDirections

private def rightAngle : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.2,-p.1)
  invFun q := (-q.2,q.1)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := continuous_snd.prodMk continuous_fst.neg
  continuous_invFun := continuous_snd.neg.prodMk continuous_fst

private theorem measurePreserving_rightAngle : MeasurePreserving rightAngle volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_neg volume)).comp measurePreserving_swap

private lemma lipschitz_rightAngle : LipschitzWith 1 rightAngle := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max (dist p.2 q.2) (dist (-p.1) (-q.1)) ≤ (1:ℝ) * max (dist p.1 q.1) (dist p.2 q.2)
  rw [dist_neg_neg,one_mul,max_comm]

private structure IncrementData where
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  C₁ : ℝ≥0
  C₂ : ℝ≥0
  lipA : LipschitzWith C₁ a
  lipB : LipschitzWith C₂ b
  boundA : Bornology.IsBounded (range a)
  boundB : Bornology.IsBounded (range b)
  signs : ∀ᵐ p, 0 ≤ partialU a p ∧ 0 ≤ partialV a p ∧ partialU b p ≤ 0 ∧ 0 ≤ partialV b p
  intT : Integrable (partialV a)
  intS : Integrable (fun p => -partialU b p)
  intJ : Integrable (jacobianDensity a b)

private lemma rightAngle_partials {f : ℝ × ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∀ᵐ p, partialU (f ∘ rightAngle) p = -partialV f (rightAngle p) ∧
      partialV (f ∘ rightAngle) p = partialU f (rightAngle p) := by
  filter_upwards [measurePreserving_rightAngle.quasiMeasurePreserving.ae
    (hf.ae_differentiableAt (μ := volume))] with p hp
  have hR : HasFDerivAt rightAngle ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst.neg
  have hD := (hp.hasFDerivAt.comp p hR).fderiv
  simp only [partialU, partialV, hD, ContinuousLinearMap.comp_apply]
  constructor
  · change (fderiv ℝ f (rightAngle p)) (0, -(1:ℝ)) = _
    rw [show (0,-(1:ℝ)) = -((0,1):ℝ × ℝ) by simp, map_neg]
  · change (fderiv ℝ f (rightAngle p)) (1, -(0:ℝ)) = _
    rw [neg_zero]

private lemma neg_partials {f : ℝ × ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∀ᵐ p, partialU (-f) p = -partialU f p ∧ partialV (-f) p = -partialV f p := by
  filter_upwards [hf.ae_differentiableAt (μ := volume)] with p hp
  simp [partialU,partialV,hp.hasFDerivAt.neg.fderiv]

private lemma rotated_partials (d : IncrementData) :
    ∀ᵐ p, partialU (-(d.b ∘ rightAngle)) p = partialV d.b (rightAngle p) ∧
      partialV (-(d.b ∘ rightAngle)) p = -partialU d.b (rightAngle p) ∧
      partialU (d.a ∘ rightAngle) p = -partialV d.a (rightAngle p) ∧
      partialV (d.a ∘ rightAngle) p = partialU d.a (rightAngle p) ∧
      jacobianDensity (-(d.b ∘ rightAngle)) (d.a ∘ rightAngle) p = jacobianDensity d.a d.b (rightAngle p) := by
  filter_upwards [rightAngle_partials d.lipA,rightAngle_partials d.lipB,
    neg_partials (d.lipB.comp lipschitz_rightAngle)] with p ha hb hn
  simp only [jacobianDensity,hn.1,hn.2,ha.1,ha.2,hb.1,hb.2,neg_neg]
  ring_nf
  trivial

private def IncrementData.rotate (d : IncrementData) : IncrementData where
  a := -(d.b ∘ rightAngle)
  b := d.a ∘ rightAngle
  C₁ := d.C₂
  C₂ := d.C₁
  lipA := by simpa using (d.lipB.comp lipschitz_rightAngle).neg
  lipB := by simpa using d.lipA.comp lipschitz_rightAngle
  boundA := by
    obtain ⟨M,hM⟩ := d.boundB.exists_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M,?_⟩
    rintro y ⟨q,rfl⟩
    simpa [Function.comp_def] using hM (d.b (rightAngle q)) ⟨_,rfl⟩
  boundB := d.boundA.subset (range_comp_subset_range _ _)
  signs := by
    filter_upwards [rotated_partials d,measurePreserving_rightAngle.quasiMeasurePreserving.ae d.signs] with p he h
    obtain ⟨u,v,u',v',_⟩ := he
    rw [u,v,u',v']
    exact ⟨h.2.2.2,neg_nonneg.mpr h.2.2.1,neg_nonpos.mpr h.2.1,h.1⟩
  intT := (measurePreserving_rightAngle.integrable_comp_of_integrable d.intS).congr
    ((rotated_partials d).mono fun _ h => h.2.1.symm)
  intS := (measurePreserving_rightAngle.integrable_comp_of_integrable d.intT).congr
    ((rotated_partials d).mono fun _ h => by simp only [h.2.2.1,neg_neg]; rfl)
  intJ := (measurePreserving_rightAngle.integrable_comp_of_integrable d.intJ).congr
    ((rotated_partials d).mono fun _ h => h.2.2.2.2.symm)

private lemma rotated_integrals (d : IncrementData) :
    (∫ p, partialV d.rotate.a p) = (∫ p, -partialU d.b p) ∧
    (∫ p, -partialU d.rotate.b p) = (∫ p, partialV d.a p) ∧
    (∫ p, jacobianDensity d.rotate.a d.rotate.b p) = ∫ p, jacobianDensity d.a d.b p := by
  let M := rightAngle.toMeasurableEquiv.measurableEmbedding
  constructor
  · exact (integral_congr_ae ((rotated_partials d).mono fun _ h => h.2.1)).trans
      (measurePreserving_rightAngle.integral_comp M (fun p => -partialU d.b p))
  constructor
  · apply (integral_congr_ae _).trans (measurePreserving_rightAngle.integral_comp M (partialV d.a))
    filter_upwards [rotated_partials d] with p h
    change -partialU (d.a ∘ rightAngle) p = _
    rw [h.2.2.1,neg_neg]
  · exact (integral_congr_ae ((rotated_partials d).mono fun _ h => h.2.2.2.2)).trans
      (measurePreserving_rightAngle.integral_comp M (jacobianDensity d.a d.b))

private lemma rotated_set (d : IncrementData) (k : ℝ) (s t : Bool) :
    rightAngle ⁻¹' incrementSet d.a d.b k t (!s) ⊆ incrementSet d.rotate.a d.rotate.b k s t := by
  rintro ⟨u,v⟩ ⟨ℓ,hℓ,h,hh,hH,hV⟩
  refine ⟨h,hh,ℓ,hℓ,?_,?_⟩
  · cases s
    · change ℓ ≤ k * (-d.b (v,-u) - -d.b (v,-(u-h)))
      change ℓ ≤ k * (d.b (v,-u+h)-d.b (v,-u)) at hV
      rw [show -(u-h) = -u+h by ring,neg_sub_neg]
      exact hV
    · change ℓ ≤ k * (-d.b (v,-(u+h)) - -d.b (v,-u))
      change ℓ ≤ k * (d.b (v,-u)-d.b (v,-u-h)) at hV
      rw [show -(u+h) = -u-h by ring,neg_sub_neg]
      exact hV
  · cases t <;> exact hH

private def IncrementData.estimate (d : IncrementData) (k : ℝ) (s t : Bool) : ℝ :=
  let T := ∫ p, partialV d.a p
  let S := ∫ p, -partialU d.b p
  let J := ∫ p, jacobianDensity d.a d.b p
  if s = t then 2*k*(T+2*k*J)+4*k*S else 2*k*(S+2*k*J)+4*k*T

private def OrientationEstimate (s t : Bool) : Prop :=
  ∀ d : IncrementData, ∀ k > 0,
    volume (incrementSet d.a d.b k s t) ≤ ENNReal.ofReal (d.estimate k s t)

private lemma rotate_estimate {s t : Bool} (h : OrientationEstimate s t) :
    OrientationEstimate t (!s) := by
  intro d k hk
  have H := h d.rotate k hk
  obtain ⟨hT,hS,hJ⟩ := rotated_integrals d
  calc _ = volume (rightAngle ⁻¹' incrementSet d.a d.b k t (!s)) :=
          (measurePreserving_rightAngle.measure_preimage_emb rightAngle.toMeasurableEquiv.measurableEmbedding _).symm
    _ ≤ volume (incrementSet d.rotate.a d.rotate.b k s t) := measure_mono (rotated_set d k s t)
    _ ≤ _ := by
      convert H using 2
      cases s <;> cases t <;> simp only [IncrementData.estimate,hT,hS,hJ] <;> rfl

/-- Reflecting the coordinates and exchanging the two profiles gives the four orientations of (2)
from the estimate for two forward intervals. -/
theorem increments_bound_of_forward
    (hfwd : ∀ (a b : ℝ × ℝ → ℝ) (C₁ C₂ : ℝ≥0),
      LipschitzWith C₁ a → LipschitzWith C₂ b →
      Bornology.IsBounded (range a) → Bornology.IsBounded (range b) →
      (∀ᵐ p, 0 ≤ partialU a p ∧ 0 ≤ partialV a p ∧ partialU b p ≤ 0 ∧ 0 ≤ partialV b p) →
      Integrable (partialV a) → Integrable (fun p => -partialU b p) → Integrable (jacobianDensity a b) →
      ∀ k > 0, volume (incrementSet a b k true true) ≤ ENNReal.ofReal
        (2*k*((∫ p, partialV a p)+2*k*(∫ p, jacobianDensity a b p))+4*k*(∫ p, -partialU b p))) :
    IncrementsBound := by
  have hf : OrientationEstimate true true := fun d k hk =>
    hfwd d.a d.b d.C₁ d.C₂ d.lipA d.lipB d.boundA d.boundB d.signs d.intT d.intS d.intJ k hk
  have h1 := rotate_estimate hf
  have h2 := rotate_estimate h1
  have h3 := rotate_estimate h2
  intro a b C₁ C₂ ha hb ba bb hs hT hS hJ k hk s t
  let d : IncrementData := ⟨a,b,C₁,C₂,ha,hb,ba,bb,hs,hT,hS,hJ⟩
  cases s <;> cases t
  · exact h2 d k hk
  · exact h3 d k hk
  · exact h1 d k hk
  · exact hf d k hk
end Bressan.TwoDirections
