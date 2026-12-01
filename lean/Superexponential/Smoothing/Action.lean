import Superexponential.Smoothing.Concatenation
import Superexponential.Smoothing.ShearFlow

/-! Integrated gradient cost under concatenation.

Adapted from `lean/Bressan/Action.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
namespace Superexponential.Smoothing.Concatenation

def density (X : IncompressibleFlow) (t : ℝ) :=
  ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)

theorem gradientSize_smul (c : ℝ) (L : Plane →L[ℝ] Plane) :
    gradientSize (c • L) = |c| * gradientSize L := by
  unfold gradientSize
  simp only [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

theorem gradientSize_cont : Continuous gradientSize := by
  unfold gradientSize
  fun_prop

theorem density_continuous (X : IncompressibleFlow) : Continuous (density X) := by
  let I := Ico (0:ℝ) 1
  let K := Icc (0:ℝ) 1
  have cell : unitCell = Shear.coords ⁻¹' (I ×ˢ I) := by
    ext p
    change (∀ i : Fin 2, p i ∈ I) ↔ p 0 ∈ I ∧ p 1 ∈ I
    exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by fin_cases i <;> tauto⟩
  have cD : Continuous (fun q : ℝ × Plane => fderiv ℝ (X.velocity q.1) q.2) := by
    have h : ContDiff ℝ ∞ (fun q : (ℝ × Plane) × Plane => X.velocity q.1.1 q.2) :=
      X.smoothVelocity.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (h.fderiv (n := 0) contDiff_snd (by decide)).continuous
  have cinv : Continuous (Shear.coords.symm : (ℝ × ℝ) → Plane) := by
    change Continuous (fun q : ℝ × ℝ => WithLp.toLp 2 (![q.1,q.2] : Fin 2 → ℝ))
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi; intro i; fin_cases i <;> fun_prop
  let g := fun (t : ℝ) (q : ℝ × ℝ) => gradientSize (fderiv ℝ (X.velocity t) (Shear.coords.symm q))
  have cg : Continuous g.uncurry := gradientSize_cont.comp
    (cD.comp (continuous_fst.prodMk (cinv.comp continuous_snd)))
  have eq : density X = fun t => ∫ q in K ×ˢ K, g t q := by
    funext t
    have ht := Shear.coords_preserves.setIntegral_preimage_emb Shear.coords.measurableEmbedding (g t) (I ×ˢ I)
    simp only [g,MeasurableEquiv.symm_apply_apply] at ht
    unfold density
    rw [cell, ht]
    change (∫ q in I ×ˢ I, g t q ∂volume.prod volume) = ∫ q in K ×ˢ K, g t q ∂volume.prod volume
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    simp only [I,K,restrict_Ico_eq_restrict_Icc]
  rw [eq]
  exact continuous_parametric_integral_of_continuous cg (isCompact_Icc.prod isCompact_Icc)

theorem density_field (X Y : IncompressibleFlow) (t : ℝ) :
    density (append X Y) t = deriv first t * density X (first t) + deriv second t * density Y (second t) := by
  have spatial (Z : IncompressibleFlow) (s : ℝ) : Differentiable ℝ (Z.velocity s) :=
    (Z.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => (s,p)))).differentiable (by decide)
  have calcOne (Z : IncompressibleFlow) (s c : ℝ) (hc : 0 ≤ c) :
      (∫ p in unitCell, gradientSize (fderiv ℝ (fun q => c • Z.velocity s q) p)) =
      c * density Z s := by
    have hh (p : Plane) : fderiv ℝ (fun q => c • Z.velocity s q) p = c • fderiv ℝ (Z.velocity s) p :=
      ((spatial Z s p).hasFDerivAt.const_smul c).fderiv
    simp_rw [hh, gradientSize_smul, abs_of_nonneg hc]
    rw [integral_const_mul]; rfl
  have fmono : Monotone first := Real.smoothTransition.monotone.comp (fun x y h => by linarith)
  have smono : Monotone second := Real.smoothTransition.monotone.comp (fun x y h => by linarith)
  by_cases early : t < 2/3
  · have dz : deriv second t = 0 := by rw [(second_idle early).deriv_eq]; simp
    unfold density append field
    simp only [dz,zero_smul,add_zero,zero_mul]
    exact calcOne X _ _ fmono.deriv_nonneg
  · have dz : deriv first t = 0 := by
      rw [(first_done (show 1/3 < t by linarith)).deriv_eq]; simp
    unfold density append field
    simp only [dz,zero_smul,zero_add,zero_mul]
    exact calcOne Y _ _ smono.deriv_nonneg

theorem cost_append (X Y : IncompressibleFlow) :
    cost (append X Y) = cost X + cost Y := by
  change (∫ t in (0:ℝ)..1, density (append X Y) t) = _
  simp_rw [density_field]
  have changeTime (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (Z : IncompressibleFlow) :
      (∫ t in (0:ℝ)..1, deriv k t * density Z (k t)) = ∫ s in k 0..k 1, density Z s := by
    simpa only [mul_comm,Function.comp_apply] using intervalIntegral.integral_comp_mul_deriv
      (a := (0:ℝ)) (b := 1) (g := density Z) (fun t _ => (hk.differentiable (by decide) t).hasDerivAt)
      (hk.continuous_deriv (by decide)).continuousOn (density_continuous Z)
  have ii (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (Z : IncompressibleFlow) :
      IntervalIntegrable (fun t => deriv k t * density Z (k t)) volume 0 1 :=
    ((hk.continuous_deriv (by decide)).mul ((density_continuous Z).comp hk.continuous)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii first first_smooth X) (ii second second_smooth Y),
    changeTime first first_smooth, changeTime second second_smooth]
  have f0 : first 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have f1 : first 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have s0 : second 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have s1 : second 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [f0,f1,s0,s1]; rfl

end Superexponential.Smoothing.Concatenation
