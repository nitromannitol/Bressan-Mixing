import Bressan.TwoDirectionsIncrementsDefs
import Bressan.TwoDirectionsIncrementOrientations
import Bressan.TwoDirectionsMaximalSlices
import Bressan.LipschitzArea

/-! # The estimate for two increments on the plane (Section 4.1) -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Bressan.TwoDirections

/-- The sets in (5) are Borel for continuous profiles in each of the four orientations. -/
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

/-- Formula (6) for the change of coordinates `w = u - K b(u,v)`. -/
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

/-- A forward witness in (5), with the two lengths specified. -/
def ForwardWitness (a b : ℝ × ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (ℓ h : ℝ) : Prop :=
  0 < ℓ ∧ 0 < h ∧ h ≤ k * (a (p.1 + ℓ, p.2) - a p) ∧
    ℓ ≤ k * (b (p.1, p.2 + h) - b p)

/-- The first case of (5), where the inverse coordinate reaches the far endpoint, is bounded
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
  let F := a ∘ e.symm
  have hsnd (q : ℝ × ℝ) : q.2 = (e.symm q).2 := by
    simpa only [e.apply_symm_apply] using congrArg Prod.snd (he (e.symm q))
  have hEq (q : ℝ × ℝ) : e.symm q = ((e.symm q).1,q.2) := Prod.ext rfl (hsnd q).symm
  have hmono (w : ℝ) : Monotone fun v => F (w,v) := by
    intro v v' hv
    change a (e.symm (w,v)) ≤ a (e.symm (w,v'))
    rw [hEq (w,v), hEq (w,v')]
    exact (hau v (hU w hv)).trans (hav _ hv)
  let t := 1/(2*k)
  apply le_trans _ (le_trans (hvol _ (measurableSet_verticalSlopeSet hcomp.continuous t))
    ((volume_verticalSlopeSet_le hcomp hmono hint (show 0 < t by dsimp [t]; positivity)).trans_eq ?_))
  · apply measure_mono
    rintro p ⟨ℓ,h,⟨hℓ,hh,hx,hy⟩, hreach⟩
    have hE : (e p).2 = p.2 := by rw [he]
    refine ⟨2*h, by positivity, ?_⟩
    change t*(2*h) ≤ a (e.symm ((e p).1, (e p).2+2*h)) - a (e.symm (e p))
    rw [e.symm_apply_apply, hE, hEq]
    have HH := (hau p.2 hreach).trans (hav _ (by linarith : p.2 ≤ p.2+2*h))
    dsimp only [t, Prod.snd] at *
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left HH hk.le]
  · congr 1
    dsimp [t]
    field_simp

/-- The second case of (5) is bounded by two one-sided maximal estimates, first in `u` and
then in `v`. -/
theorem volume_increment_not_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    {C : ℝ≥0} (hb : LipschitzWith C b) (hbu : ∀ v, Antitone fun u => b (u, v))
    (hbv : ∀ u, Monotone fun v => b (u, v)) (hint : Integrable (fun p => -partialU b p))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      (e.symm ((e p).1, p.2 + 2*h)).1 < p.1 + ℓ} ≤
      ENNReal.ofReal (4 * k * ∫ p, -partialU b p) := by
  let g (q : ℝ × ℝ) := -b q.swap
  let t := 1/(2*k)
  let Y := Prod.swap ⁻¹' verticalSlopeSet g t
  have hswap : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
  have hg : LipschitzWith C g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [g, dist_neg_neg, Prod.dist_eq, Prod.fst_swap, Prod.snd_swap,
      max_comm (dist x.2 y.2)] using hb.dist_le_mul x.swap y.swap
  have hY : MeasurableSet Y := measurable_swap (measurableSet_verticalSlopeSet hg.continuous t)
  have hd : partialV g =ᵐ[volume] fun q => -partialU b q.swap := by
    filter_upwards [hswap.quasiMeasurePreserving.ae (hb.ae_differentiableAt (μ := volume))]
      with q hq
    have hdS : HasFDerivAt (@Prod.swap ℝ ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    exact congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D (0,1)) ((hq.hasFDerivAt.comp q hdS).neg.fderiv)
  have hgint : Integrable (partialV g) := hint.swap.congr hd.symm
  have htot : (∫ q, partialV g q) = ∫ p, -partialU b p :=
    (integral_congr_ae hd).trans (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (fun p => -partialU b p))
  have hvol : volume Y ≤ ENNReal.ofReal ((∫ p, -partialU b p) / t) := by
    rw [show volume Y = volume (verticalSlopeSet g t) from
      hswap.measure_preimage (measurableSet_verticalSlopeSet hg.continuous t).nullMeasurableSet]
    rw [← htot]
    apply volume_verticalSlopeSet_le hg (fun u x y h => neg_le_neg (hbu u h)) hgint
    dsimp [t]; positivity
  let S : Set (ℝ × ℝ) := {p | ∃ ℓ > 0, ∃ h > 0, ℓ ≤ k*(b (p.1,p.2+h)-b p) ∧
    (e.symm ((e p).1,p.2+2*h)).1 ≤ p.1+ℓ}
  have hS : MeasurableSet S := by
    let W := {q : (ℝ × ℝ) × (ℝ × ℝ) | Real.exp q.2.1 ≤
      k*(b (q.1.1,q.1.2+Real.exp q.2.2)-b q.1) ∧
      (e.symm ((e q.1).1,q.1.2+2*Real.exp q.2.2)).1 ≤ q.1.1+Real.exp q.2.1}
    have hW : IsClosed W := by
      have hbc := hb.continuous
      apply IsClosed.inter
      · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp q.2.1)
          (g := fun q => k*(b (q.1.1,q.1.2+Real.exp q.2.2)-b q.1)) <;> fun_prop
      · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => (e.symm ((e q.1).1,q.1.2+2*Real.exp q.2.2)).1)
          (g := fun q => q.1.1+Real.exp q.2.1) <;> fun_prop
    have hEq : S = Prod.fst '' W := by
      ext p
      constructor
      · rintro ⟨ℓ,hℓ,h,hh,hh1,hh2⟩
        refine ⟨(p,Real.log ℓ,Real.log h),?_,rfl⟩
        simpa only [W,mem_setOf_eq,Real.exp_log hℓ,Real.exp_log hh] using And.intro hh1 hh2
      · rintro ⟨⟨p,u,v⟩,hw,rfl⟩
        exact ⟨_,Real.exp_pos u,_,Real.exp_pos v,hw⟩
    rw [hEq]
    exact measurableSet_image_fst_of_isClosed hW
  have hinc : {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      (e.symm ((e p).1,p.2+2*h)).1 < p.1+ℓ} ⊆ S := by
    rintro p ⟨ℓ,h,⟨hℓ,hh,-,h2⟩,hg'⟩
    exact ⟨ℓ,hℓ,h,hh,h2,hg'.le⟩
  let f := Y.indicator (fun _ => (1:ℝ))
  have hfin := hvol.trans_lt ENNReal.ofReal_lt_top
  have hfi : Integrable f := (integrableOn_const hfin.ne).integrable_indicator hY
  have hfi0 : 0 ≤ᵐ[volume] f := ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  have hfirst : volume S ≤ ENNReal.ofReal ((∫ q, f q) / (1/2:ℝ)) := by
    apply volume_le_of_vertical_averages hS hfi hfi0 (by norm_num)
    apply ae_of_all
    rintro u v ⟨ℓ,hℓ,h,hh,hv,hbound⟩
    let p := (u,v)
    let w := (e p).1
    have hew : w = u-2*k*b p := by simp [w, p, he]
    have hYmem (y : ℝ) (hy : y ∈ Icc (v+h) (v+2*h)) : (u,y) ∈ Y := by
      let U := (e.symm (w,y)).1
      have hU' : U ≤ u+ℓ := (hU w hy.2).trans hbound
      have hEq := he (e.symm (w,y))
      rw [e.apply_symm_apply] at hEq
      have hsnd : (e.symm (w,y)).2 = y := (congrArg Prod.snd hEq).symm
      have hid : U-2*k*b (U,y) = w := by
        have h1 := (congrArg Prod.fst hEq).symm
        change U-2*k*b (e.symm (w,y)) = w at h1
        rwa [show e.symm (w,y) = (U,y) from Prod.ext rfl hsnd] at h1
      have hincr := hbv u hy.1
      have hdecr := hbu y hU'
      refine ⟨ℓ,hℓ,?_⟩
      change (1/(2*k))*ℓ ≤ -b (u+ℓ,y)- -b (u,y)
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      change ℓ ≤ k * (b (u,v+h) - b (u,v)) at hv
      dsimp only [p] at hew
      nlinarith [mul_le_mul_of_nonneg_left hincr hk.le, mul_le_mul_of_nonneg_left hdecr hk.le]
    refine ⟨2*h, by positivity, ?_⟩
    have hlo : v ≤ v+h := by linarith
    have hhi : v+h ≤ v+2*h := by linarith
    have hconst : (∫ y in v+h..v+2*h, f (u,y)) = h := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) ?_, intervalIntegral.integral_const]
      · simp; ring
      · intro y hy
        exact indicator_of_mem (hYmem y (uIcc_of_le hhi ▸ hy)) _
    have hsint (l r : ℝ) : IntervalIntegrable (fun y => f (u,y)) volume l r := by
      apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
      · exact ((measurable_const.indicator hY).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · apply ae_of_all
        intro y
        by_cases hy : (u,y) ∈ Y <;> simp [f, hy]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsint v (v+h))
      (hsint (v+h) (v+2*h)), hconst]
    have hnn : 0 ≤ ∫ y in v..v+h, f (u,y) := intervalIntegral.integral_nonneg_of_forall hlo (fun y =>
      indicator_nonneg (s := Y) (fun _ _ => zero_le_one) (u,y))
    linarith
  have h0 : 0 ≤ ∫ p, -partialU b p := by
    rw [← htot]
    apply integral_nonneg_of_ae
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with p hp
    exact (hasDerivAt_vertical hp).nonneg_of_monotone (fun x y h => neg_le_neg (hbu p.1 h))
  have hto : volume.real Y ≤ (∫ p, -partialU b p) / t := by
    have H := (ENNReal.toReal_le_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hvol
    rwa [ENNReal.toReal_ofReal (div_nonneg h0 (show 0 ≤ t by dsimp [t]; positivity))] at H
  rw [show (∫ q, f q) = volume.real Y from integral_indicator_one hY] at hfirst
  apply (measure_mono hinc).trans (hfirst.trans (ENNReal.ofReal_le_ofReal _))
  dsimp [t] at hto
  field_simp at hto ⊢
  linarith

/-- The orientation-dependent bound proved in Lemma 4 of
*Mixing by turns and shears in two directions*. -/
theorem increments_bound : IncrementsBound := by
  apply increments_bound_of_forward
  intro a b C₁ C₂ ha hb ba bb hsign hT hS hJ k hk
  have monotoneV {f : ℝ × ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
      (hF : ∀ᵐ p, 0 ≤ partialV f p) (u : ℝ) : Monotone fun v => f (u,v) := by
    have hswap : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
    have hL : LipschitzWith C (f ∘ Prod.swap) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Function.comp_apply,Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,
        max_comm (dist x.2 y.2)] using hf.dist_le_mul x.swap y.swap
    apply monotone_horizontal_of_ae_partialU_nonneg (a := f ∘ Prod.swap) hL _ u
    filter_upwards [hswap.quasiMeasurePreserving.ae (hF.and (hf.ae_differentiableAt (μ := volume)))]
      with p hp
    have hdSwap : HasFDerivAt (@Prod.swap ℝ ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    unfold partialU
    rw [(hp.2.hasFDerivAt.comp p hdSwap).fderiv]
    exact hp.1
  have hau := monotone_horizontal_of_ae_partialU_nonneg ha (hsign.mono (fun _ h => h.1))
  have hav := monotoneV ha (hsign.mono (fun _ h => h.2.1))
  have hbu (v : ℝ) : Antitone fun u => b (u,v) := by
    have hneg : ∀ᵐ p, 0 ≤ partialU (-b) p := by
      filter_upwards [hsign,hb.ae_differentiableAt (μ := volume)] with p hp hd
      simpa only [partialU,hd.hasFDerivAt.neg.fderiv,neg_apply,neg_nonneg]
        using hp.2.2.1
    have hm := monotone_horizontal_of_ae_partialU_nonneg hb.neg hneg v
    exact fun x y h => neg_le_neg_iff.mp (hm h)
  have hbv := monotoneV hb (hsign.mono (fun _ h => h.2.2.2))
  obtain ⟨e, he, -, ⟨C,he'⟩, hU, hVol⟩ := exists_increment_homeomorph hb bb hbu hbv
    (K := 2*k) (by positivity)
  obtain ⟨hint,heq⟩ := integral_partialV_comp_symm ha hb (by positivity : 0 < 2*k)
    e he he' (hsign.mono fun _ h => h.2.2.1) hT hJ
  have hA := volume_increment_reaching_le hk hau hav e he hU hVol (ha.comp he') hint
  have hB := volume_increment_not_reaching_le (a := a) hk hb hbu hbv hS e he hU
  rw [heq] at hA
  have hnonnegT : 0 ≤ ∫ p, partialV a p := integral_nonneg_of_ae (hsign.mono (fun _ h => h.2.1))
  have hnonnegS : 0 ≤ ∫ p, -partialU b p := integral_nonneg_of_ae (hsign.mono (fun _ h => neg_nonneg.mpr h.2.2.1))
  have hnonnegJ : 0 ≤ ∫ p, jacobianDensity a b p := integral_nonneg_of_ae
    (hsign.mono (fun _ h => sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h.2.1 h.2.2.1).trans
      (mul_nonneg h.1 h.2.2.2))))
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_trans _ (add_le_add hA hB)
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  rintro p ⟨ℓ,hℓ,h,hh,hx,hy⟩
  rcases le_or_gt (p.1+ℓ) (e.symm ((e p).1,p.2+2*h)).1 with hle | hlt
  · exact Or.inl ⟨ℓ,h,⟨hℓ,hh,hx,hy⟩,hle⟩
  · exact Or.inr ⟨ℓ,h,⟨hℓ,hh,hx,hy⟩,hlt⟩


/-- Lemma 4. The set in (5) is Borel in every orientation, with area bounded by the same
expression in the three integrals. -/
theorem increments_bound_symmetric (a b : ℝ × ℝ → ℝ) (C₁ C₂ : ℝ≥0)
    (ha : LipschitzWith C₁ a) (hb : LipschitzWith C₂ b)
    (hba : Bornology.IsBounded (range a)) (hbb : Bornology.IsBounded (range b))
    (hsign : ∀ᵐ p, 0 ≤ partialU a p ∧ 0 ≤ partialV a p ∧ partialU b p ≤ 0 ∧ 0 ≤ partialV b p)
    (h₁ : Integrable (partialV a)) (h₂ : Integrable (fun p => -partialU b p))
    (h₃ : Integrable (jacobianDensity a b)) (k : ℝ) (hk : 0 < k) (uForward vForward : Bool) :
    let J₁ := ∫ p, partialV a p
    let J₂ := ∫ p, -partialU b p
    let J₃ := ∫ p, jacobianDensity a b p
    MeasurableSet (incrementSet a b k uForward vForward) ∧
      volume (incrementSet a b k uForward vForward) ≤ ENNReal.ofReal (6*k*max J₁ J₂ + 4*k^2*J₃) := by
  let J₁ := ∫ p, partialV a p
  let J₂ := ∫ p, -partialU b p
  have hmax₁ := mul_le_mul_of_nonneg_left (le_max_left J₁ J₂) hk.le
  have hmax₂ := mul_le_mul_of_nonneg_left (le_max_right J₁ J₂) hk.le
  refine ⟨measurableSet_incrementSet ha.continuous hb.continuous k uForward vForward, ?_⟩
  apply (increments_bound a b C₁ C₂ ha hb hba hbb hsign h₁ h₂ h₃ k hk uForward vForward).trans
  apply ENNReal.ofReal_le_ofReal
  dsimp only [J₁,J₂] at hmax₁ hmax₂
  split <;> nlinarith only [hmax₁,hmax₂]

end Bressan.TwoDirections
