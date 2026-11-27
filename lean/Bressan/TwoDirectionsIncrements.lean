import Bressan.TwoDirectionsIncrementsDefs
import Bressan.OneSidedMaximal
import Bressan.LipschitzArea

/-! # The estimate for two increments on the plane -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Bressan.TwoDirections

/-- The sets in (2) are Borel for continuous profiles in each of the four orientations. -/
theorem measurableSet_incrementSet {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (k : ℝ) (uForward vForward : Bool) : MeasurableSet (incrementSet a b k uForward vForward) := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | Real.exp q.2.2 ≤
      k * oneSidedIncrement (fun u => a (u, q.1.2)) q.1.1 (Real.exp q.2.1) uForward ∧
    Real.exp q.2.1 ≤ k * oneSidedIncrement (fun v => b (q.1.1, v)) q.1.2 (Real.exp q.2.2) vForward}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp q.2.2)
          (g := fun q => k * oneSidedIncrement (fun u => a (u, q.1.2)) q.1.1
            (Real.exp q.2.1) uForward)
      · fun_prop
      · cases uForward <;> dsimp [oneSidedIncrement] <;> fun_prop
    · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp q.2.1)
          (g := fun q => k * oneSidedIncrement (fun v => b (q.1.1, v)) q.1.2
            (Real.exp q.2.2) vForward)
      · fun_prop
      · cases vForward <;> dsimp [oneSidedIncrement] <;> fun_prop
  have eq : incrementSet a b k uForward vForward = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨ℓ, hℓ, h, hh, hu, hv⟩
      refine ⟨(p, Real.log ℓ, Real.log h), ?_, rfl⟩
      simpa only [S, mem_setOf_eq, Real.exp_log hℓ, Real.exp_log hh] using And.intro hu hv
    · rintro ⟨⟨z, s, t⟩, h, rfl⟩
      exact ⟨_, Real.exp_pos s, _, Real.exp_pos t, h⟩
  rw [eq]
  obtain ⟨K, hK, hEq⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hS (subset_univ _)).image continuous_fst
  rw [← hEq]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

private lemma hasDerivAt_horizontal {a : ℝ × ℝ → ℝ} {x v : ℝ} (h : DifferentiableAt ℝ a (x,v)) :
    HasDerivAt (fun t => a (t,v)) (partialU a (x,v)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v))

/-- A Lipschitz function whose first partial derivative is nonnegative almost everywhere is
nondecreasing on each horizontal line. -/
theorem monotone_horizontal_of_ae_partialU_nonneg {a : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (ha : LipschitzWith C a) (h : ∀ᵐ p, 0 ≤ partialU a p) (v : ℝ) :
    Monotone fun u => a (u, v) := by
  have hgrad := h.and (ha.ae_differentiableAt (μ := volume))
  have hver := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgrad)
  intro x y hxy
  have hclosed : IsClosed {w : ℝ | a (x,w) ≤ a (y,w)} := isClosed_le
    (ha.continuous.comp (continuous_const.prodMk continuous_id))
    (ha.continuous.comp (continuous_const.prodMk continuous_id))
  have hall : ∀ᵐ w, a (x,w) ≤ a (y,w) := by
    filter_upwards [hver] with w hw
    have hs : LipschitzWith C (fun u => a (u,w)) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro p q
      simpa [Prod.dist_eq] using ha.dist_le_mul (p,w) (q,w)
    have hd : 0 ≤ᵐ[volume] deriv (fun u => a (u,w)) := hw.mono fun u hu => by
      rw [(hasDerivAt_horizontal hu.2).deriv]
      exact hu.1
    have hdiff := hs.lipschitzOnWith.absolutelyContinuousOnInterval
      (a := x) (b := y) |>.integral_deriv_eq_sub
    exact sub_nonneg.mp (hdiff ▸ intervalIntegral.integral_nonneg_of_ae hxy hd)
  have hdense := Measure.dense_of_ae hall
  have hl : closure {w : ℝ | a (x,w) ≤ a (y,w)} = univ := hdense.closure_eq
  have hmem : v ∈ closure {w : ℝ | a (x,w) ≤ a (y,w)} := by rw [hl]; trivial
  rw [hclosed.closure_eq] at hmem
  exact hmem

private lemma horizontal_expand {b : ℝ × ℝ → ℝ} (hu : ∀ v, Antitone fun u => b (u,v))
    {K : ℝ} (hK : 0 < K) (v x y : ℝ) (hxy : x ≤ y) :
    y - x ≤ (y - K*b (y,v)) - (x-K*b (x,v)) := by
  have h := mul_le_mul_of_nonneg_left (hu v hxy) hK.le
  linarith

private lemma horizontal_dist_le {b : ℝ × ℝ → ℝ} (hu : ∀ v, Antitone fun u => b (u,v))
    {K : ℝ} (hK : 0 < K) (v x y : ℝ) :
    dist x y ≤ dist (x-K*b (x,v)) (y-K*b (y,v)) := by
  rcases le_total x y with h | h
  · have H := horizontal_expand hu hK v x y h
    simpa only [Real.dist_eq, neg_sub, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp ((sub_nonneg.mpr h).trans H)))] using H
  · have H := horizontal_expand hu hK v y x h
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg ((sub_nonneg.mpr h).trans H)] using H

private lemma increment_lipschitz {b : ℝ × ℝ → ℝ} {C : ℝ≥0} (hb : LipschitzWith C b)
    {K : ℝ} (hK : 0 ≤ K) :
    LipschitzWith (1 + K.toNNReal * C) (fun p : ℝ × ℝ => (p.1-K*b p, p.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hu := (max_le_iff.mp (le_refl (dist p q))).1
  have hv := (max_le_iff.mp (le_refl (dist p q))).2
  change max (dist (p.1-K*b p) (q.1-K*b q)) (dist p.2 q.2) ≤ _
  rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal _ hK]
  apply max_le
  · calc dist (p.1-K*b p) (q.1-K*b q) ≤ dist p.1 q.1 + dist (K*b p) (K*b q) := dist_sub_sub_le _ _ _ _
      _ = dist p.1 q.1 + K * dist (b p) (b q) := by rw [Real.dist_eq (K*b p), ← mul_sub, abs_mul, abs_of_nonneg hK, Real.dist_eq (b p)]
      _ ≤ dist p q + K*(C*dist p q) := add_le_add hu (mul_le_mul_of_nonneg_left (hb.dist_le_mul _ _) hK)
      _ = _ := by ring
  · exact hv.trans (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right (by positivity)))

/-- The map `(u,v) ↦ (u - K b(u,v),v)` is bi-Lipschitz. Its inverse increases in the
second coordinate along each vertical line, and its preimage does not increase area. -/
theorem exists_increment_homeomorph {b : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (hb : LipschitzWith C b) (hbdd : Bornology.IsBounded (range b))
    (hu : ∀ v, Antitone fun u => b (u, v)) (hv : ∀ u, Monotone fun v => b (u, v))
    {K : ℝ} (hK : 0 < K) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ p, e p = (p.1 - K * b p, p.2)) ∧
      (∃ C₁ : ℝ≥0, LipschitzWith C₁ e) ∧ (∃ C₂ : ℝ≥0, LipschitzWith C₂ e.symm) ∧
      (∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) ∧
      ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s := by
  let F (p : ℝ × ℝ) := (p.1 - K*b p, p.2)
  have hLip := increment_lipschitz hb hK.le
  have hmono (v : ℝ) : StrictMono fun u => u-K*b (u,v) := fun x y h =>
    sub_pos.mp ((sub_pos.mpr h).trans_le (horizontal_expand hu hK v x y h.le))
  have hBij : Function.Bijective F := by
    constructor
    · rintro ⟨x,v⟩ ⟨x',v'⟩ h
      obtain hvv : v = v' := congrArg Prod.snd h
      subst v'
      exact Prod.ext ((hmono v).injective (congrArg Prod.fst h)) rfl
    · rintro ⟨w,v⟩
      obtain ⟨M, hM, hbd⟩ := hbdd.exists_pos_norm_le
      let lo := w-K*M
      let hi := w+K*M
      have H (u : ℝ) := abs_le.mp (hbd (b (u,v)) ⟨_,rfl⟩)
      have hc : Continuous (fun u => u-K*b (u,v)) :=
        continuous_id.sub (continuous_const.mul (hb.continuous.comp (continuous_id.prodMk continuous_const)))
      have hlo : lo-K*b (lo,v) ≤ w := by dsimp [lo]; nlinarith [(H lo).1]
      have hhi : w ≤ hi-K*b (hi,v) := by dsimp [hi]; nlinarith [(H hi).2]
      have hlh : lo ≤ hi := by dsimp [lo,hi]; nlinarith
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc hlh hc.continuousOn ⟨hlo, hhi⟩
      exact ⟨(x,v), Prod.ext hx rfl⟩
  let e := Equiv.ofBijective F hBij
  have he (p : ℝ × ℝ) : e p = F p := rfl
  have hback (q : ℝ × ℝ) : F (e.symm q) = q := e.apply_symm_apply q
  have hsnd (q : ℝ × ℝ) : (e.symm q).2 = q.2 := by
    change (F (e.symm q)).2 = q.2
    exact congrArg Prod.snd (hback q)
  have hfst (q : ℝ × ℝ) : (e.symm q).1-K*b (e.symm q) = q.1 := congrArg Prod.fst (hback q)
  have hLip' : LipschitzWith (1+K.toNNReal*C) e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have hd := horizontal_dist_le hu hK (e.symm p).2 (e.symm p).1 (e.symm q).1
    let z := (e.symm q).1 - K*b ((e.symm q).1, (e.symm p).2)
    have htemp : dist z q.1 ≤ K*C*dist p.2 q.2 := by
      rw [← hfst q, show e.symm q = ((e.symm q).1, (e.symm q).2) by rfl,
        show dist z ((e.symm q).1 - K*b ((e.symm q).1,(e.symm q).2)) =
          K * dist (b ((e.symm q).1,(e.symm p).2)) (b ((e.symm q).1,(e.symm q).2)) by
          have hid (x u v : ℝ) : dist (x-K*u) (x-K*v) = K * dist u v := by
            rw [Real.dist_eq, show (x-K*u)-(x-K*v)=K*(v-u) by ring,
              abs_mul, abs_of_pos hK, Real.dist_eq, abs_sub_comm]
          exact hid _ _ _]
      have hh := hb.dist_le_mul ((e.symm q).1,(e.symm p).2) ((e.symm q).1,(e.symm q).2)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hh
      exact (mul_le_mul_of_nonneg_left hh hK.le).trans_eq (by rw [hsnd, hsnd, mul_assoc])
    change max _ _ ≤ _
    rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal _ hK.le]
    have hu' : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hv' : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    have h1 : 1 ≤ 1 + K*(C:ℝ) := le_add_of_nonneg_right (by positivity)
    apply max_le
    · change dist (e.symm p).1 (e.symm q).1 ≤ _
      calc _ ≤ dist p.1 z := by simpa only [← hfst p, z] using hd
        _ ≤ dist p.1 q.1 + dist q.1 z := dist_triangle _ _ _
        _ ≤ dist p q + K*C*dist p q := add_le_add hu'
          ((dist_comm q.1 z ▸ htemp).trans (mul_le_mul_of_nonneg_left hv' (by positivity)))
        _ = _ := by ring
    · change dist (e.symm p).2 (e.symm q).2 ≤ _
      rw [hsnd, hsnd]
      exact hv'.trans (le_mul_of_one_le_left dist_nonneg h1)
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ⟨e,hLip.continuous,hLip'.continuous⟩
  refine ⟨H, he, ⟨_,hLip⟩, ⟨_,hLip'⟩, ?_, ?_⟩
  · intro w v v' hvv
    let x := (e.symm (w,v)).1
    let y := (e.symm (w,v')).1
    apply (hmono v').le_iff_le.mp
    change x-K*b (x,v') ≤ y-K*b (y,v')
    have he1 := hfst (w,v)
    have he2 := hfst (w,v')
    have hbg : b (x,v) ≤ b (x,v') := hv x hvv
    have htv (r : ℝ) : e.symm (w,r) = ((e.symm (w,r)).1,r) := Prod.ext rfl (hsnd _)
    change x-K*b (e.symm (w,v)) = w at he1
    change y-K*b (e.symm (w,v')) = w at he2
    conv at he1 => lhs; rhs; rhs; arg 1; rw [htv v]
    conv at he2 => lhs; rhs; rhs; arg 1; rw [htv v']
    dsimp [x,y] at *
    linarith [mul_le_mul_of_nonneg_left hbg hK.le]
  · intro s hs
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (H.continuous.measurable hs),
      Measure.prod_apply_symm hs]
    apply lintegral_mono
    intro v
    let ψ := fun w : ℝ => (e.symm (w,v)).1
    have hψ (w : ℝ) : ψ w - K*b (ψ w,v) = w := by
      have hEq : e.symm (w,v) = (ψ w, v) := Prod.ext rfl (hsnd _)
      simpa only [hEq] using hfst (w,v)
    have hψLip : LipschitzWith 1 ψ := by
      apply LipschitzWith.of_dist_le_mul
      intro w w'
      simpa only [hψ, NNReal.coe_one, one_mul] using horizontal_dist_le hu hK v (ψ w) (ψ w')
    let slice := (fun w : ℝ => (w,v)) ⁻¹' s
    have heq : (fun x : ℝ => (x,v)) ⁻¹' (H ⁻¹' s) = ψ '' slice := by
      ext x
      constructor
      · intro hx
        refine ⟨x-K*b (x,v), hx, ?_⟩
        exact congrArg Prod.fst (e.symm_apply_apply (x,v))
      · rintro ⟨w, hw, rfl⟩
        change (ψ w-K*b (ψ w,v),v) ∈ s
        rwa [hψ]
    change volume ((fun x : ℝ => (x,v)) ⁻¹' (H ⁻¹' s)) ≤ volume slice
    rw [heq]
    simpa only [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul]
      using hψLip.hausdorffMeasure_image_le (d := 1) zero_le_one slice

private lemma derivative_apply_pair (D : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    D (x,y) = x * D (1,0) + y * D (0,1) := by
  have H : (x,y) = x • (1,0) + y • (0,1) := by ext <;> simp
  rw [H, D.map_add, D.map_smul, D.map_smul, smul_eq_mul, smul_eq_mul]

private lemma det_eq_two (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private lemma hasFDerivAt_coords {b : ℝ × ℝ → ℝ} {p} (hd : DifferentiableAt ℝ b p) (K : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1-K*b q, q.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ) - K • fderiv ℝ b p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (hasFDerivAt_fst.sub (hd.hasFDerivAt.const_smul K)).prodMk hasFDerivAt_snd

/-- Formula (3) for the change of coordinates `w = u - K b(u,v)`. -/
theorem integral_partialV_comp_symm {a b : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ≥0}
    (ha : LipschitzWith C₁ a) (hb : LipschitzWith C₂ b) {K : ℝ} (hK : 0 < K)
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - K * b p, p.2))
    {C₃ : ℝ≥0} (he' : LipschitzWith C₃ e.symm) (hsign : ∀ᵐ p, partialU b p ≤ 0)
    (hT : Integrable (partialV a)) (hJ : Integrable (jacobianDensity a b)) :
    Integrable (partialV (a ∘ e.symm)) ∧
    (∫ p, partialV (a ∘ e.symm) p) = (∫ p, partialV a p) + K * ∫ p, jacobianDensity a b p := by
  let F := a ∘ e.symm
  have hF := (ha.comp he').ae_differentiableAt (μ := volume)
  have heqd : (⇑e) = (fun q : ℝ × ℝ => (q.1 - K*b q,q.2)) := funext he
  have hF' : ∀ᵐ p, DifferentiableAt ℝ F (e p) := by
    rw [ae_iff]
    have himg : {p | ¬ DifferentiableAt ℝ F (e p)} = e.symm '' {q | ¬ DifferentiableAt ℝ F q} := by
      ext p
      constructor
      · exact fun h => ⟨e p,h,e.symm_apply_apply p⟩
      · rintro ⟨q,h,rfl⟩
        simpa only [mem_setOf_eq, e.apply_symm_apply] using h
    rw [himg]
    exact addHaar_image_null_of_lipschitz volume he' (ae_iff.mp hF)
  have hdensity : (fun p => |(fderiv ℝ e p).det| * partialV F (e p)) =ᵐ[volume]
      fun p => partialV a p + K * jacobianDensity a b p := by
    filter_upwards [hb.ae_differentiableAt (μ := volume), hF', hsign] with p hbd hFd hbu
    let T := ((ContinuousLinearMap.fst ℝ ℝ ℝ) - K • fderiv ℝ b p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have heD : HasFDerivAt e T p := heqd ▸ hasFDerivAt_coords hbd K
    have hT1 : T (1,0) = (1-K*partialU b p,0) := rfl
    have hT2 : T (0,1) = (0-K*partialV b p,1) := rfl
    have heta := hFd.hasFDerivAt.comp p heD
    have hFe : F ∘ e = a := by funext q; simp [F]
    rw [hFe] at heta
    have hU : partialU a p = (1-K*partialU b p) * partialU F (e p) := by
      unfold partialU
      rw [heta.fderiv, ContinuousLinearMap.comp_apply, hT1, derivative_apply_pair]
      dsimp [partialU]
      ring
    have hV : partialV a p = -K*partialV b p * partialU F (e p) + partialV F (e p) := by
      unfold partialV partialU
      rw [heta.fderiv, ContinuousLinearMap.comp_apply, hT2, derivative_apply_pair]
      dsimp [partialV]
      ring
    have hdet : (fderiv ℝ e p).det = 1-K*partialU b p := by
      rw [heD.fderiv, det_eq_two, hT1, hT2]
      ring
    rw [hdet, abs_of_nonneg (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hK.le hbu])]
    simp only [jacobianDensity, hV, hU]
    ring
  have hdom := hT.add (hJ.const_mul K)
  have hsrc : Integrable (fun p => |(fderiv ℝ e p).det| • partialV F (e p)) := hdom.congr hdensity.symm
  obtain ⟨D,hLip⟩ : ∃ D, LipschitzWith D e := by
    rw [heqd]
    exact ⟨_, increment_lipschitz hb hK.le⟩
  have hS : volume (e '' {p | ¬ DifferentiableAt ℝ e p}) = 0 :=
    addHaar_image_null_of_lipschitz volume hLip (ae_iff.mp hLip.ae_differentiableAt)
  let G := {p | DifferentiableAt ℝ e p}
  have hG : G =ᵐ[volume] univ := (ae_eq_univ.mpr hLip.ae_differentiableAt)
  have hGm : MeasurableSet G := measurableSet_of_differentiableAt ℝ e
  have him : e '' G =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    filter_upwards [compl_mem_ae_iff.mpr hS] with p hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    by_contra hc
    exact hp ⟨e.symm p, hc, e.apply_symm_apply p⟩
  have htrans := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hGm
    (fun p hp => (hp : DifferentiableAt ℝ e p).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn (partialV F)
  have heint := integral_image_eq_integral_abs_det_fderiv_smul volume hGm
    (fun p hp => (hp : DifferentiableAt ℝ e p).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn (partialV F)
  rw [integrableOn_congr_set_ae him, integrableOn_univ, integrableOn_congr_set_ae hG, integrableOn_univ] at htrans
  rw [setIntegral_congr_set him, setIntegral_univ, setIntegral_congr_set hG, setIntegral_univ] at heint
  exact ⟨htrans.mpr hsrc, heint.trans ((integral_congr_ae hdensity).trans (by
    rw [integral_add hT (hJ.const_mul K), integral_const_mul]))⟩

/-- A forward witness in (2), with the two lengths specified. -/
def ForwardWitness (a b : ℝ × ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (ℓ h : ℝ) : Prop :=
  0 < ℓ ∧ 0 < h ∧ h ≤ k * (a (p.1 + ℓ, p.2) - a p) ∧
    ℓ ≤ k * (b (p.1, p.2 + h) - b p)

/-- The first case of (2), where the inverse coordinate reaches the far endpoint, is bounded
by the forward maximal inequality in `v`. -/
theorem volume_increment_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hau : ∀ v, Monotone fun u => a (u, v)) (hav : ∀ u, Monotone fun v => a (u, v))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1)
    (hvol : ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s)
    {C : ℝ≥0} (hcomp : LipschitzWith C (a ∘ e.symm)) (hint : Integrable (partialV (a ∘ e.symm))) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      p.1 + ℓ ≤ (e.symm ((e p).1, p.2 + 2*h)).1} ≤
      ENNReal.ofReal (2 * k * ∫ p, partialV (a ∘ e.symm) p) := by
  sorry

/-- The second case of (2) is bounded by two one-sided maximal estimates, first in `u` and
then in `v`. -/
theorem volume_increment_not_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    {C : ℝ≥0} (hb : LipschitzWith C b) (hbu : ∀ v, Antitone fun u => b (u, v))
    (hbv : ∀ u, Monotone fun v => b (u, v)) (hint : Integrable (fun p => -partialU b p))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      (e.symm ((e p).1, p.2 + 2*h)).1 < p.1 + ℓ} ≤
      ENNReal.ofReal (4 * k * ∫ p, -partialU b p) := by
  sorry

/-- Lemma 1 of *Mixing by turns and shears in two directions*. -/
theorem increments_bound : IncrementsBound := by
  sorry

end Bressan.TwoDirections
