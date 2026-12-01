import Superexponential.Smoothing.Base
import Superexponential.Smoothing.PeriodicShear

/-! Explicit smooth periodic vertical shears as witnesses of the flow conditions.

Adapted from `lean/Bressan/ShearFlow.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Superexponential.Smoothing.Shear

def vertical : Plane := EuclideanSpace.single 1 1

def horizontal : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] theorem horizontal_apply (p : Plane) : horizontal p = p 0 := rfl

@[simp] theorem vertical_zero : vertical 0 = 0 := by
  simp [vertical, EuclideanSpace.single]
@[simp] theorem vertical_one : vertical 1 = 1 := by
  simp [vertical, EuclideanSpace.single]

def velocity (f : ℝ → ℝ) (p : Plane) := f (horizontal p) • vertical
def move (f : ℝ → ℝ) (t : ℝ) (p : Plane) := p + t • velocity f p

theorem smooth_velocity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (velocity f) :=
  (hf.comp horizontal.contDiff).smul contDiff_const

theorem smooth_motion {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (move f)) :=
  contDiff_snd.add (contDiff_fst.smul ((smooth_velocity hf).comp contDiff_snd))

@[simp] theorem move_horizontal (f : ℝ → ℝ) (t : ℝ) (p : Plane) :
    horizontal (move f t p) = horizontal p := by
  simp [move, velocity, PiLp.add_apply, PiLp.smul_apply]

theorem derivative_time (f : ℝ → ℝ) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => move f s p) (velocity f (move f t p)) t := by
  have eq : velocity f (move f t p) = velocity f p  := by
    unfold velocity
    rw [move_horizontal]
  rw [eq]
  simpa [move] using ((hasDerivAt_id t).smul_const (velocity f p)).const_add p

def rankOne (a : ℝ) : Plane →L[ℝ] Plane := (a • horizontal).smulRight vertical

theorem derivative_velocity {f : ℝ → ℝ} (hf : Differentiable ℝ f) (p : Plane) :
    HasFDerivAt (velocity f) (rankOne (deriv f (horizontal p))) p := by
  have h := (((hf (horizontal p)).hasDerivAt.comp_hasFDerivAt p horizontal.hasFDerivAt).smul_const vertical)
  exact h

theorem derivative_space {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (p : Plane) :
    HasFDerivAt (move f t) (ContinuousLinearMap.id ℝ Plane + t • rankOne (deriv f (horizontal p))) p :=
  (hasFDerivAt_id p).add ((derivative_velocity hf p).const_smul t)

theorem jacobian (t a : ℝ) :
    ((ContinuousLinearMap.id ℝ Plane + t • rankOne a).toLinearMap.det) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    rankOne, EuclideanSpace.single]

theorem frobenius (a : ℝ) : gradientSize (rankOne a) = |a| := by
  simp [gradientSize, Fin.sum_univ_two, rankOne, horizontal, EuclideanSpace.single,
    EuclideanSpace.proj, PiLp.single_apply, vertical, norm_smul, Real.sqrt_sq_eq_abs]

def coords : Plane ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.toLp 2 _).symm.trans MeasurableEquiv.finTwoArrow

theorem coords_preserves : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem preserves {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    MeasurePreserving (move f t) volume volume := by
  let g (q : ℝ × ℝ) := (q.1, q.2 + t * f q.1)
  have hg : MeasurePreserving g volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (measurable_snd.add (measurable_const.mul (hf.comp measurable_fst)))
      (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (t * f x)).map_eq)
  have hconj := (MeasurePreserving.symm coords coords_preserves).comp (hg.comp coords_preserves)
  have eq : move f t = coords.symm ∘ g ∘ coords := by
    funext p
    apply coords.injective
    rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    change ((move f t p) 0, (move f t p) 1) = (p 0, p 1 + t * f (p 0))
    simp [move, velocity, PiLp.add_apply, PiLp.smul_apply]
  rwa [eq]

def flow (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfper : ∀ x (k : ℤ), f (x+k) = f x) :
    IncompressibleFlow where
  velocity := fun _ => velocity f
  trajectory := move f
  smoothVelocity := (smooth_velocity hf).comp contDiff_snd
  smoothTrajectory := smooth_motion hf
  periodic := by
    intro t p k
    change f (p 0 + (k 0 : ℝ)) • vertical = f (p 0) • vertical
    rw [hfper]
  equivariant := by
    intro t p k
    unfold move velocity
    change p + lattice k + t • (f (p 0 + (k 0 : ℝ)) • vertical) =
      p + t • (f (p 0) • vertical) + lattice k
    rw [hfper]; abel
  initial := by funext p; simp [move]
  solves := fun t _ p => derivative_time f t p
  jacobian := by
    intro t _ p
    rw [(derivative_space (hf.differentiable (by decide)) t p).fderiv]
    exact jacobian _ _
  preservesArea := fun t _ => preserves hf.continuous.measurable t

theorem unitCell_integral (g : ℝ → ℝ) :
    (∫ p in unitCell, g (horizontal p)) = ∫ x in (0:ℝ)..1, g x := by
  let I := Ico (0:ℝ) 1
  have cell : unitCell = coords ⁻¹' (I ×ˢ I) := by
    ext p
    change (∀ i : Fin 2, p i ∈ I) ↔ p 0 ∈ I ∧ p 1 ∈ I
    exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by fin_cases i <;> tauto⟩
  have transf := coords_preserves.setIntegral_preimage_emb coords.measurableEmbedding
    (fun q : ℝ × ℝ => g q.1) (I ×ˢ I)
  change (∫ x in coords ⁻¹' (I ×ˢ I), g (horizontal x)) = ∫ y in I ×ˢ I, g y.1 at transf
  rw [cell, transf]
  have prod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    g (fun _ : ℝ => (1:ℝ)) I I
  simpa [I, Measure.volume_eq_prod, Set.Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ico_eq_integral_Ioc, Real.volume_real_Ioc] using prod

theorem flow_cost (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (per : ∀ x (k:ℤ), f (x+k) = f x) :
    cost (flow f hf per) = ∫ x in (0:ℝ)..1, |deriv f x| := by
  unfold cost
  change (∫ _t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (velocity f) p)) = _
  simp_rw [(derivative_velocity (hf.differentiable (by decide)) _).fderiv, frobenius]
  rw [unitCell_integral (fun x => |deriv f x|)]
  simp

theorem pulse_cost {a w b v : ℝ} (ha : 0 < a) (hw : 0 < w) (hv : 0 < v)
    (hab : a+w ≤ b) (hb : b+v < 1) (height : ℝ) :
    ∃ X : IncompressibleFlow, X.velocity = (fun _ => velocity (fun x => height * Cutoff.periodicWindow a w b v x)) ∧
      cost X ≤ 2 * |height| := by
  let f := Cutoff.periodicWindow a w b v
  have hs : ContDiff ℝ ∞ f := Cutoff.smooth_periodicWindow ha hw hv hab hb
  have hper : ∀ x (k:ℤ), height * f (x+k) = height * f x := by
    intro x k; rw [show f (x+k) = f x from Cutoff.periodicWindow_add_int _ _ _ _ _ _]
  refine ⟨flow _ (contDiff_const.mul hs) hper, rfl, ?_⟩
  rw [flow_cost]
  have eq : (∫ x in (0:ℝ)..1, |deriv (fun t => height * f t) x|) =
      ∫ x in (0:ℝ)..1, |height| * |deriv (Cutoff.window a w b v) x| := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have agree : f =ᶠ[𝓝 x] Cutoff.window a w b v := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      change Cutoff.window a w b v (Int.fract y) = _
      rw [Int.fract_eq_self.2 ⟨hy.1.le,hy.2⟩]
    change |deriv (fun t => height * f t) x| = |height| * |deriv (Cutoff.window a w b v) x|
    rw [deriv_const_mul _ ((hs.differentiable (by decide)) x), abs_mul, agree.deriv_eq]
  rw [eq, intervalIntegral.integral_const_mul, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (Cutoff.variation hw hv (by norm_num)) (abs_nonneg height)

/-- Smooth the two jumps of a vertical strip shear. Its actual time-one map
agrees with the ideal shear outside a set of arbitrarily small area per period.
The gradient cost bound is independent of the permitted exceptional area. -/
theorem approximate_pulse {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (height : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (X : IncompressibleFlow) (bad : Set Plane), MeasurableSet bad ∧
      volume (unitCell ∩ bad) ≤ ENNReal.ofReal η ∧ cost X ≤ 2 * |height| ∧
      ∀ p ∉ bad, X.trajectory 1 p = p +
        (if a < Int.fract (horizontal p) ∧ Int.fract (horizontal p) ≤ b then height else 0) • vertical := by
  let w := min ((b-a)/2) (min ((1-b)/2) (η/4))
  have hw : 0 < w := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h1 : a+w ≤ b := by have := min_le_left ((b-a)/2) (min ((1-b)/2) (η/4)); dsimp [w]; linarith
  have h2 : b+w < 1 := by
    have h : w ≤ (1-b)/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h3 : w+w ≤ η := by
    have h : w ≤ η/4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let f := fun x => height * Cutoff.periodicWindow a w b w x
  have hs : ContDiff ℝ ∞ f := contDiff_const.mul (Cutoff.smooth_periodicWindow ha hw hw h1 h2)
  have hp : ∀ x (k:ℤ), f (x+k) = f x := by
    intro x k; simp [f, Cutoff.periodicWindow_add_int]
  let X := flow f hs hp
  let E := Icc a (a+w) ∪ Icc b (b+w)
  let bad := (fun p : Plane => Int.fract (horizontal p)) ⁻¹' E
  refine ⟨X, bad, (measurableSet_Icc.union measurableSet_Icc).preimage
    (measurable_fract.comp horizontal.continuous.measurable), ?_, ?_, ?_⟩
  · have sub : unitCell ∩ bad ⊆ coords ⁻¹' (E ×ˢ Ico (0:ℝ) 1) := by
      intro p h
      have hE : Int.fract (p 0) ∈ E := h.2
      rw [Int.fract_eq_self.2 (h.1 0)] at hE
      exact ⟨hE,h.1 1⟩
    calc
      _ ≤ _ := measure_mono sub
      _ = volume (E ×ˢ Ico (0:ℝ) 1) := coords_preserves.measure_preimage_equiv _
      _ = volume E := by simp [Measure.volume_eq_prod, Measure.prod_prod]
      _ ≤ volume (Icc a (a+w)) + volume (Icc b (b+w)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal η := by
        simp only [Real.volume_Icc, add_sub_cancel_left]
        rw [← ENNReal.ofReal_add hw.le hw.le]
        exact ENNReal.ofReal_le_ofReal h3
  · obtain ⟨Y,hv,hy⟩ := pulse_cost ha hw hw h1 h2 height
    have eq : cost X = cost Y := by simp only [cost, hv]; rfl
    exact eq.le.trans hy
  · intro p hgood
    have outside : Int.fract (horizontal p) ∉ E := hgood
    have h : Int.fract (horizontal p) ≤ a ∨ Int.fract (horizontal p) ∈ Icc (a+w) b ∨
          b+w ≤ Int.fract (horizontal p) := by
      simp only [E,mem_union,mem_Icc,not_or,not_and] at outside
      by_cases left : Int.fract (horizontal p) ≤ a
      · exact Or.inl left
      by_cases right : Int.fract (horizontal p) ≤ b
      · exact Or.inr (Or.inl ⟨(lt_of_not_ge (outside.1 (le_of_not_ge left))).le, right⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge (outside.2 (le_of_not_ge right))).le)
    change p + (1:ℝ) • (f (horizontal p) • vertical) = _
    simp only [one_smul,f,Cutoff.agrees_with_shear hw hw h1 _ h]
    split <;> simp

end Superexponential.Smoothing.Shear
