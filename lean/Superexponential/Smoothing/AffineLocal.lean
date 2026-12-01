import Superexponential.Smoothing.AffineCost
import Superexponential.Smoothing.AffineSupport
import Superexponential.Smoothing.PeriodicFlow
import Superexponential.Smoothing.Action

/-! Transport of the reference-square motion into the periodic flow
interface, with its physical action and endpoint exceptions.

Adapted from `lean/Bressan/AffineLocal.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory
open scoped ContDiff ENNReal

/-- The shape of the reference-square motion supplied by the analytic
construction. The uniform support bound applies to all times. -/
structure ReferenceFlow where
  v : Pair → Pair
  F : ℝ → Pair → Pair
  r : ℝ
  r_nonneg : 0 ≤ r
  r_small : r < 1
  smooth_v : ContDiff ℝ ∞ v
  smooth_F : ContDiff ℝ ∞ (Function.uncurry F)
  initial : F 0=id
  solves : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun s => F s z) (v (F t z)) t
  bijective : ∀ t ∈ Icc (0:ℝ) 1, Function.Bijective (F t)
  jacobian : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, (fderiv ℝ (F t) z).toLinearMap.det=1
  field_support : ∀ z ∉ Chart.inner r, v z=0
  motion_support : ∀ t z, z ∉ Chart.inner r → F t z=z

namespace Chart
variable (c : Chart)

structure Fits : Prop where
  left : 0 ≤ c.left
  right : c.right ≤ 1
  bottom : 0 ≤ c.bottom
  top : c.top ≤ 1

def localFlow (fit : c.Fits) (R : ReferenceFlow) : Periodization.LocalFlow where
  v := fun _ => c.field R.v
  F := c.motion R.F
  a := c.lowMargin R.r
  b := c.highMargin R.r
  positive := (c.margins R.r_nonneg R.r_small fit.left fit.right fit.bottom fit.top).1
  ordered := (c.margins R.r_nonneg R.r_small fit.left fit.right fit.bottom fit.top).2.1
  interior := (c.margins R.r_nonneg R.r_small fit.left fit.right fit.bottom fit.top).2.2
  velocitySupport := c.support_field R.field_support
  motionSupport := c.support_motion R.motion_support
  smoothV := (c.smooth_field R.smooth_v).comp contDiff_snd
  smoothF := c.smooth_motion R.smooth_F
  initial := c.motion_zero R.initial
  solves := fun t ht => c.motion_solves (R.solves t ht)
  bijective := fun t ht => c.motion_bijective (R.bijective t ht)
  jacobian := fun t ht => c.determinant_motion
    ((R.smooth_F.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun z : Pair => (t,z)))).differentiable (by simp))
    (R.jacobian t ht)

theorem action_le (fit : c.Fits) (R : ReferenceFlow) {C : ℝ} (hC : 0 ≤ C)
    (base : ∫⁻ z, ENNReal.ofReal (Smooth.entrySum (fderiv ℝ R.v z)) ≤ ENNReal.ofReal C) :
    cost (c.localFlow fit R).periodicFlow ≤ 4*(max c.a c.b)^2*C := by
  rw [Periodization.LocalFlow.action]
  change (∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (c.field R.v) p)) ≤ _
  simp only [intervalIntegral.integral_const,sub_zero,one_smul]
  let g := fun p : Plane => gradientSize (fderiv ℝ (c.field R.v) p)
  have cont : Continuous g :=
    Concatenation.gradientSize_cont.comp ((c.smooth_field R.smooth_v).continuous_fderiv (by simp))
  have nn : ∀ p, 0 ≤ g p := fun _ => gradientSize_nonneg _
  have cap : ∫⁻ p in unitCell, ENNReal.ofReal (g p) ≤ ENNReal.ofReal (4*(max c.a c.b)^2*C) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*(max c.a c.b)^2)]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      ((c.lintegral_gradient_field R.smooth_v).trans (mul_le_mul_right base _))
  change (∫ p in unitCell, g p) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) cont.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top cap).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Chart
end Superexponential.Smoothing.AffineRect
