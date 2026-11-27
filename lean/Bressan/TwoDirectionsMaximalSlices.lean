import Bressan.TwoDirectionsIncrementsDefs
import Bressan.OneSidedMaximal

/-! # The one-sided and uncentered maximal estimates of Section 4.1 on vertical lines -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Bressan.TwoDirections

/-- Apply the forward maximal inequality on almost every vertical section of a measurable set. -/
lemma volume_le_of_vertical_averages {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hf : Integrable f) (hf0 : 0 ≤ᵐ[volume] f)
    {t : ℝ} (ht : 0 < t)
    (hw : ∀ᵐ u, ∀ v, (u,v) ∈ s → ∃ r > 0, t*r ≤ ∫ y in v..v+r, f (u,y)) :
    volume s ≤ ENNReal.ofReal ((∫ p, f p) / t) := by
  rw [volume_eq_prod, prod_apply hs]
  calc _ ≤ ∫⁻ u, ENNReal.ofReal ((∫ y, f (u,y)) / t) := by
        apply lintegral_mono_ae
        filter_upwards [hw, hf.prod_right_ae, ae_ae_of_ae_prod hf0] with u hu hint h0
        apply le_trans _ (volume_oneSidedMaximalLevel_le hint h0 ht true)
        apply measure_mono
        intro v hv z hz
        obtain ⟨r, hr, hh⟩ := hu v hv
        exact ⟨r, hr, (mul_lt_mul_of_pos_right hz hr).trans_le hh⟩
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hf.integral_prod_left).div_const t) _,
          integral_div, ← integral_prod f hf]
        filter_upwards [ae_ae_of_ae_prod hf0] with u hu
        exact div_nonneg (integral_nonneg_of_ae hu) ht.le

/-- The derivative on a vertical line agrees with the vertical partial derivative at points
of differentiability. -/
lemma hasDerivAt_vertical {a : ℝ × ℝ → ℝ} {u y : ℝ} (h : DifferentiableAt ℝ a (u,y)) :
    HasDerivAt (fun t => a (u,t)) (partialV a (u,y)) y :=
  h.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y u).prodMk (hasDerivAt_id' y))

/-- The projection of a closed subset of a σ-compact product is Borel in a Hausdorff space. -/
lemma measurableSet_image_fst_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [SigmaCompactSpace (X × Y)]
    {s : Set (X × Y)} (h : IsClosed s) : MeasurableSet (Prod.fst '' s) := by
  obtain ⟨K, hK, hEq⟩ := (isSigmaCompact_univ.of_isClosed_subset h (subset_univ _)).image continuous_fst
  rw [← hEq]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- Base points of forward vertical intervals on which the slope reaches the given level. -/
def verticalSlopeSet (f : ℝ × ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r > 0, t*r ≤ f (p.1,p.2+r) - f p}

lemma measurableSet_verticalSlopeSet {f : ℝ × ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    MeasurableSet (verticalSlopeSet f t) := by
  let W := {q : (ℝ × ℝ) × ℝ | t*Real.exp q.2 ≤ f (q.1.1, q.1.2 + Real.exp q.2) - f q.1}
  have hw : IsClosed W := isClosed_le (continuous_const.mul (Real.continuous_exp.comp continuous_snd))
    ((hf.comp (by fun_prop)).sub (hf.comp continuous_fst))
  have heq : verticalSlopeSet f t = Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨r, hr, h⟩
      refine ⟨(p, Real.log r), ?_, rfl⟩
      simpa only [W, mem_setOf_eq, Real.exp_log hr] using h
    · rintro ⟨⟨p,r⟩, h, rfl⟩
      exact ⟨_,Real.exp_pos r,h⟩
  rw [heq]
  exact measurableSet_image_fst_of_isClosed hw

/-- The area of a forward slope level set is at most the integrated vertical derivative divided
by the level. -/
lemma volume_verticalSlopeSet_le {f : ℝ × ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hmono : ∀ u : ℝ, Monotone fun v => f (u,v)) (hint : Integrable (partialV f)) {t : ℝ} (ht : 0 < t) :
    volume (verticalSlopeSet f t) ≤ ENNReal.ofReal ((∫ p, partialV f p) / t) := by
  have hD := hf.ae_differentiableAt (μ := volume)
  apply volume_le_of_vertical_averages (measurableSet_verticalSlopeSet hf.continuous _) hint _ ht
  · filter_upwards [ae_ae_of_ae_prod hD] with u hu
    rintro v ⟨r,hr,h⟩
    refine ⟨r,hr,h.trans_eq ?_⟩
    have hL : LipschitzWith C (fun y => f (u,y)) := by simpa only [mul_one, Function.comp_def] using hf.comp (LipschitzWith.prodMk_left u)
    have heq : deriv (fun y => f (u,y)) =ᵐ[volume] fun y => partialV f (u,y) :=
      hu.mono fun y hy => (hasDerivAt_vertical hy).deriv
    rw [← hL.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub (a := v) (b := v+r)]
    exact intervalIntegral.integral_congr_ae (heq.mono fun _ h _ => h)
  · exact hD.mono fun p hp => (hasDerivAt_vertical hp).nonneg_of_monotone (hmono _)


/-- The vertical intervals with one endpoint at the base point and absolute slope at least t. -/
def verticalUncenteredSlopeSet (f : ℝ × ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ y ≠ p.2, t * |y-p.2| ≤ |f (p.1,y)-f p|}

lemma measurableSet_verticalUncenteredSlopeSet {f : ℝ × ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    MeasurableSet (verticalUncenteredSlopeSet f t) := by
  let W (a : ℝ) := {q : (ℝ × ℝ) × ℝ | t * Real.exp q.2 ≤ |f (q.1.1,q.1.2 + a * Real.exp q.2)-f q.1|}
  have hwm (a : ℝ) : IsClosed (W a) := isClosed_le (continuous_const.mul (Real.continuous_exp.comp continuous_snd))
    (by fun_prop)
  have heq : verticalUncenteredSlopeSet f t = Prod.fst '' W 1 ∪ Prod.fst '' W (-1) := by
    ext p
    constructor
    · rintro ⟨y,hy,h⟩
      rcases lt_or_gt_of_ne hy with h' | h'
      · right
        refine ⟨(p,Real.log (p.2-y)),?_,rfl⟩
        simp only [W, mem_setOf_eq, Real.exp_log (sub_pos.mpr h'), neg_one_mul]
        rw [show p.2 + -(p.2-y)=y by ring]
        rwa [abs_of_neg (sub_neg.mpr h'), neg_sub] at h
      · left
        refine ⟨(p,Real.log (y-p.2)),?_,rfl⟩
        simpa only [W,mem_setOf_eq,Real.exp_log (sub_pos.mpr h'), one_mul,add_sub_cancel,
          abs_of_pos (sub_pos.mpr h')] using h
    · rintro (⟨⟨p,r⟩,h,rfl⟩ | ⟨⟨p,r⟩,h,rfl⟩)
      · refine ⟨p.2+Real.exp r, by linarith [Real.exp_pos r], ?_⟩
        simpa [W,add_sub_cancel_left,abs_of_pos (Real.exp_pos r)] using h
      · refine ⟨p.2 + -Real.exp r, by linarith [Real.exp_pos r], ?_⟩
        simpa [W,add_sub_cancel_left,abs_of_pos (Real.exp_pos r)] using h
  rw [heq]
  exact (measurableSet_image_fst_of_isClosed (hwm 1)).union (measurableSet_image_fst_of_isClosed (hwm (-1)))

/-- The uncentered slope estimate follows by taking the union of forward and backward intervals. -/
lemma volume_verticalUncenteredSlopeSet_le {f : ℝ × ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hmono : ∀ u : ℝ, Monotone fun v => f (u,v)) (hint : Integrable (partialV f)) {t : ℝ} (ht : 0 < t) :
    volume (verticalUncenteredSlopeSet f t) ≤ ENNReal.ofReal (2 * (∫ p, partialV f p) / t) := by
  let g := fun p : ℝ × ℝ => -f (-p)
  have hg : LipschitzWith C g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [g,dist_neg_neg] using hf.dist_le_mul (-x) (-y)
  have hng := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).quasiMeasurePreserving
  have hd : partialV g =ᵐ[volume] fun p => partialV f (-p) := by
    filter_upwards [hng.ae (hf.ae_differentiableAt (μ := volume))] with p hp
    have hg' := ((hp.hasFDerivAt).comp p (hasFDerivAt_id p).neg).neg
    change (fderiv ℝ g p) (0,1) = _
    have hgd : fderiv ℝ g p = _ := hg'.fderiv
    rw [hgd]
    simp [partialV]
  have heq : (∫ p, partialV g p) = ∫ p, partialV f p :=
    (integral_congr_ae hd).trans (integral_neg_eq_self _ _)
  have hgm (u : ℝ) : Monotone fun v => g (u,v) := fun a b h => neg_le_neg (hmono (-u) (neg_le_neg h))
  have hgb := volume_verticalSlopeSet_le hg hgm (hint.comp_neg.congr hd.symm) ht
  rw [heq] at hgb
  have hfb := volume_verticalSlopeSet_le hf hmono hint ht
  have hs : verticalUncenteredSlopeSet f t ⊆ verticalSlopeSet f t ∪ (fun p => -p) ⁻¹' verticalSlopeSet g t := by
    rintro ⟨x,v⟩ ⟨y,hy,h⟩
    rcases lt_or_gt_of_ne hy with h' | h'
    · right
      refine ⟨v-y, sub_pos.mpr h', ?_⟩
      change t*(v-y) ≤ -f ( - -x, -(-v+(v-y))) - -f ( - -(x,v))
      simp only [neg_neg, show -(-v+(v-y))=y by ring]
      rw [abs_of_nonpos (sub_nonpos.mpr h'.le),neg_sub,abs_of_nonpos (sub_nonpos.mpr (hmono x h'.le)), neg_sub] at h
      linarith
    · left
      refine ⟨y-v, sub_pos.mpr h', ?_⟩
      change t*(y-v) ≤ f (x,v+(y-v))-f (x,v)
      rw [show v+(y-v)=y by ring]
      simpa only [abs_of_pos (sub_pos.mpr h'),abs_of_nonneg (sub_nonneg.mpr (hmono x h'.le))] using h
  calc _ ≤ volume (verticalSlopeSet f t) + volume ((fun p => -p) ⁻¹' verticalSlopeSet g t) :=
          (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ _ := by
      rw [Measure.measure_preimage_neg]
      calc _ ≤ ENNReal.ofReal ((∫ p,partialV f p) / t) + ENNReal.ofReal ((∫ p,partialV f p)/t) :=
            add_le_add hfb hgb
        _ = _ := by
          have h0 : 0 ≤ (∫ p, partialV f p) / t := div_nonneg (integral_nonneg_of_ae
            (hf.ae_differentiableAt.mono (fun p h => (hasDerivAt_vertical h).nonneg_of_monotone (hmono _)))) ht.le
          rw [← ENNReal.ofReal_add h0 h0]
          congr 1
          ring
end Bressan.TwoDirections
