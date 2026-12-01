import Superexponential.Smoothing.AffineMotion
import Superexponential.Smoothing.RoundedSquare

/-! Uniform spatial action under anisotropic scaling of a rectangle.

Adapted from `lean/Bressan/AffineCost.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect.Chart
open Set MeasureTheory
open scoped ENNReal ContDiff
variable (c : Chart)

theorem pair_norm_le (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

theorem linear_norm_le (z : Pair) : ‖c.linear z‖ ≤ 2 * max c.a c.b * ‖z‖ := by
  have zero : c.linear z 0 = z.1*c.a := congrArg Prod.fst (c.coord_linear z)
  have one : c.linear z 1 = z.2*c.b := congrArg Prod.snd (c.coord_linear z)
  have hx : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  calc
    _ ≤ |c.linear z 0|+|c.linear z 1| := pair_norm_le _
    _ ≤ ‖z‖*max c.a c.b + ‖z‖*max c.a c.b := by
      rw [zero,one,abs_mul,abs_mul,abs_of_pos c.ha,abs_of_pos c.hb]
      exact add_le_add (mul_le_mul hx (le_max_left _ _) c.ha.le (norm_nonneg _))
        (mul_le_mul hy (le_max_right _ _) c.hb.le (norm_nonneg _))
    _ = _ := by ring

theorem conjugate_gradient_le (L : Pair →L[ℝ] Pair) :
    gradientSize (c.conjugate L) ≤ (4*(max c.a c.b)^2/(c.a*c.b))*Smooth.entrySum L := by
  let M := max c.a c.b
  let E := Smooth.entrySum L
  have he : 0 ≤ E := Smooth.entrySum_nonneg L
  have hm : 0 < M := c.ha.trans_le (le_max_left _ _)
  let e₀ : Plane := EuclideanSpace.single 0 (1:ℝ)
  let e₁ : Plane := EuclideanSpace.single 1 (1:ℝ)
  have v₀ : c.linear.symm e₀ = (1/c.a) • ((1,0):Pair) := by
    change (e₀ 0/c.a,e₀ 1/c.b) = _
    ext <;> simp [e₀]
  have v₁ : c.linear.symm e₁ = (1/c.b) • ((0,1):Pair) := by
    change (e₁ 0/c.a,e₁ 1/c.b) = _
    ext <;> simp [e₁]
  have vec (e : Plane) (v : Pair) (s : ℝ) (hs : 0<s) (hv : ‖v‖=1)
      (h : c.linear.symm e=(1/s) • v) :
      ‖c.conjugate L e‖ ≤ (1/s)*(2*M*E) := by
    change ‖c.linear (L (c.linear.symm e))‖ ≤ _
    rw [h,map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hs)]
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hs.le)
    calc
      _ ≤ 2*M*‖L v‖ := c.linear_norm_le _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ‖L‖*‖v‖ := L.le_opNorm v
          _ ≤ E := by rw [hv,mul_one]; exact Smooth.norm_le_entrySum _
  have e0 : ‖((1,0):Pair)‖=1 := by simp [Prod.norm_def]
  have e1 : ‖((0,1):Pair)‖=1 := by simp [Prod.norm_def]
  have a0 := vec _ _ _ c.ha e0 v₀
  have a1 := vec _ _ _ c.hb e1 v₁
  have combine : gradientSize (c.conjugate L) ≤ ‖c.conjugate L e₀‖+‖c.conjugate L e₁‖ := by
    unfold gradientSize
    rw [Fin.sum_univ_two,Real.sqrt_le_left (by positivity)]
    change ‖c.conjugate L e₀‖^2+‖c.conjugate L e₁‖^2 ≤ _
    nlinarith [mul_nonneg (norm_nonneg (c.conjugate L e₀)) (norm_nonneg (c.conjugate L e₁))]
  refine combine.trans ((add_le_add a0 a1).trans ?_)
  change 1/c.a*(2*M*E) + 1/c.b*(2*M*E) ≤ 4*M^2/(c.a*c.b)*E
  have ax : c.a ≤ M := le_max_left _ _
  have bx : c.b ≤ M := le_max_right _ _
  calc
    _ = (2*M*E*(c.b+c.a))/(c.a*c.b) := by field_simp [c.ha.ne',c.hb.ne']
    _ ≤ (4*M^2*E)/(c.a*c.b) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg c.ha.le c.hb.le)
      nlinarith [mul_nonneg (mul_nonneg hm.le he) (sub_nonneg.mpr ax),
        mul_nonneg (mul_nonneg hm.le he) (sub_nonneg.mpr bx)]
    _ = _ := by ring

theorem lintegral_gradient_field {v : Pair → Pair} (hv : ContDiff ℝ ∞ v) :
    ∫⁻ p, ENNReal.ofReal (gradientSize (fderiv ℝ (c.field v) p)) ≤
      ENNReal.ofReal (4*(max c.a c.b)^2) * ∫⁻ z, ENNReal.ofReal (Smooth.entrySum (fderiv ℝ v z)) := by
  let g := fun z : Pair => ENNReal.ofReal (Smooth.entrySum (fderiv ℝ v z))
  have hg : Measurable g := by
    have df : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
    have col (w : Pair) := df.clm_apply (continuous_const (y:=w))
    exact ENNReal.measurable_ofReal.comp
      (((((col (1,0)).fst.abs.add (col (0,1)).fst.abs).add (col (1,0)).snd.abs).add (col (0,1)).snd.abs).measurable)
  have changeArea := c.unplace_preserving.lintegral_comp hg
  rw [lintegral_smul_measure] at changeArea
  let factor := 4*(max c.a c.b)^2/(c.a*c.b)
  have hf : 0 ≤ factor := by dsimp [factor]; positivity [c.ha,c.hb]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal factor * g (c.unplace p) := by
      apply lintegral_mono
      intro p
      change ENNReal.ofReal (gradientSize (fderiv ℝ (c.field v) p)) ≤
        ENNReal.ofReal factor * ENNReal.ofReal (Smooth.entrySum (fderiv ℝ v (c.unplace p)))
      rw [c.derivative_field (hv.differentiable (by simp) _),← ENNReal.ofReal_mul hf]
      exact ENNReal.ofReal_le_ofReal (c.conjugate_gradient_le _)
    _ = ENNReal.ofReal factor * (ENNReal.ofReal (c.a*c.b) * ∫⁻ z, g z) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, changeArea]; rfl
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hf]
      congr 2
      dsimp [factor]
      field_simp [c.ha.ne',c.hb.ne']

end Superexponential.Smoothing.AffineRect.Chart
