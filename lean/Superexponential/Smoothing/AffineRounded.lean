import Superexponential.Smoothing.AffineLocal
import Superexponential.Smoothing.AffineRoundedBase
import Superexponential.Smoothing.LiouvilleRotation
import Superexponential.Smoothing.SquareRealization

/-! The actual signed rounded-square motion in the reference-flow interface,
with uniform physical cost and arbitrarily small normalized exception.

Adapted from `lean/Bressan/AffineRounded.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory Superexponential.Smoothing.Smooth
open scoped ContDiff ENNReal

def roundedReference {p : ℕ} (hp : 0<p) (P : Profile) (T : ℝ) : ReferenceFlow where
  v := scaledField p P T
  F := scaledMotion p P T
  r := supportRadius P
  r_nonneg := supportRadius_nonneg P
  r_small := supportRadius_lt P
  smooth_v := by
    unfold scaledField
    exact (contDiff_rotField hp P).const_smul T
  smooth_F := (smooth_flow hp P).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  initial := by funext z; simp only [scaledMotion,mul_zero,flow_zero hp,id_eq]
  solves := fun t _ => scaledMotion_solves hp P T t
  bijective := fun t _ => flow_bijective hp P (T*t)
  jacobian := fun t _ z => flow_jacobian hp P (T*t) z
  field_support := scaledField_support hp P T
  motion_support := scaledMotion_support hp P T

theorem rounded_inverse {p : ℕ} (hp : 0<p) (P : Profile) (T : ℝ) :
    Function.LeftInverse ((roundedReference hp P (-T)).F 1) ((roundedReference hp P T).F 1) ∧
    Function.RightInverse ((roundedReference hp P (-T)).F 1) ((roundedReference hp P T).F 1) := by
  constructor
  · intro z
    simpa only [roundedReference,scaledMotion,mul_one] using flow_neg_flow hp P T z
  · intro z
    simpa only [roundedReference,scaledMotion,mul_one,neg_neg] using flow_neg_flow hp P (-T) z

namespace Chart
variable (c : Chart)

def rounded {p : ℕ} (fit : c.Fits) (hp : 0<p) (P : Profile) (T : ℝ) : Periodization.LocalFlow :=
  c.localFlow fit (roundedReference hp P T)

theorem rounded_inverse {p : ℕ} (fit : c.Fits) (hp : 0<p) (P : Profile) (T : ℝ) :
    Function.LeftInverse ((c.rounded fit hp P (-T)).F 1) ((c.rounded fit hp P T).F 1) ∧
    Function.RightInverse ((c.rounded fit hp P (-T)).F 1) ((c.rounded fit hp P T).F 1) := by
  have inv := AffineRect.rounded_inverse hp P T
  constructor
  · intro z
    change c.place ((roundedReference hp P (-T)).F 1 (c.unplace (c.place ((roundedReference hp P T).F 1 (c.unplace z))))) = z
    rw [unplace_place,inv.1,place_unplace]
  · intro z
    change c.place ((roundedReference hp P T).F 1 (c.unplace (c.place ((roundedReference hp P (-T)).F 1 (c.unplace z))))) = z
    rw [unplace_place,inv.2,place_unplace]

theorem rounded_action {p : ℕ} (fit : c.Fits) (hp : 0<p) (P : Profile) (T : ℝ)
    (bound : ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z)) ≤ 64) :
    cost (c.rounded fit hp P T).periodicFlow ≤ 4*(max c.a c.b)^2*(|T| * 64) := by
  apply c.action_le fit (roundedReference hp P T) (by positivity)
  change (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (scaledField p P T) z))) ≤ _
  rw [scaledField_cost hp P T,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (by simpa using bound) _

theorem signed_turn_action {p : ℕ} (fit : c.Fits) (hp : 0<p) (P : Profile) (T : ℝ)
    (hT : |T| ≤ 2*Real.pi)
    (bound : ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z)) ≤ 64) :
    cost (c.rounded fit hp P T).periodicFlow ≤ (128*Real.pi)*(2*max c.a c.b)^2 := by
  refine (c.rounded_action fit hp P T bound).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (max c.a c.b)) (sub_nonneg.mpr hT)]

theorem choose_profile {error : ℝ} (positive : 0<error) :
    ∃ (p : ℕ) (_ : 0<p) (P : Profile),
      volume (c.unplace ⁻¹' missed p P) < ENNReal.ofReal error ∧
      (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))) ≤ 64 := by
  have pos : 0<c.a*c.b := mul_pos c.ha c.hb
  have delta := div_pos positive pos
  obtain ⟨p,hp,P,exception,cost⟩ := square_profile delta
  refine ⟨p,hp,P,?_,cost⟩
  rw [c.volume_unplace_preimage (missed_measurable p P)]
  calc
    _ < ENNReal.ofReal (c.a*c.b)*ENNReal.ofReal (error/(c.a*c.b)) := by
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top exception
    _ = _ := by rw [← ENNReal.ofReal_mul pos.le,mul_comm (c.a*c.b) (error/(c.a*c.b)),div_mul_cancel₀ error pos.ne']

end Chart
end Superexponential.Smoothing.AffineRect
