import Superexponential.Smoothing.AffineChart

/-! Affine conjugation of the reference flow and its spatial differential.

Adapted from `lean/Bressan/AffineMotion.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect.Chart
open Set MeasureTheory
open scoped ContDiff
variable (c : Chart)

def field (v : Pair → Pair) (p : Plane) : Plane := c.linear (v (c.unplace p))
def motion (F : ℝ → Pair → Pair) (t : ℝ) (p : Plane) : Plane := c.place (F t (c.unplace p))

def conjugate (L : Pair →L[ℝ] Pair) : Plane →L[ℝ] Plane :=
  (c.linear : Pair →L[ℝ] Plane).comp (L.comp (c.linear.symm : Plane →L[ℝ] Pair))

theorem smooth_field {v : Pair → Pair} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (c.field v) := c.linear.contDiff.comp (hv.comp c.smooth_unplace)

theorem smooth_motion {F : ℝ → Pair → Pair} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (c.motion F)) :=
  c.smooth_place.comp (hF.comp (contDiff_fst.prodMk (c.smooth_unplace.comp contDiff_snd)))

theorem motion_zero {F : ℝ → Pair → Pair} (h : F 0=id) : c.motion F 0=id := by
  funext p; simp [motion,h]

theorem motion_bijective {F : ℝ → Pair → Pair} {t : ℝ} (h : Function.Bijective (F t)) :
    Function.Bijective (c.motion F t) := by
  have bij : Function.Bijective c.unplace := ⟨(show Function.LeftInverse c.place c.unplace from c.place_unplace).injective,
    (show Function.RightInverse c.place c.unplace from c.unplace_place).surjective⟩
  exact c.place_bijective.comp (h.comp bij)

theorem motion_solves {v : Pair → Pair} {F : ℝ → Pair → Pair} {t : ℝ}
    (h : ∀ z, HasDerivAt (fun s => F s z) (v (F t z)) t) (p : Plane) :
    HasDerivAt (fun s => c.motion F s p) (c.field v (c.motion F t p)) t := by
  have deriv := (c.hasFDerivAt_place (F t (c.unplace p))).comp_hasDerivAt t (h (c.unplace p))
  simp only [field,motion,unplace_place]
  convert! deriv using 1

theorem derivative_field {v : Pair → Pair} {p : Plane} (hv : DifferentiableAt ℝ v (c.unplace p)) :
    fderiv ℝ (c.field v) p = c.conjugate (fderiv ℝ v (c.unplace p)) :=
  (c.linear.hasFDerivAt.comp p (hv.hasFDerivAt.comp p (c.hasFDerivAt_unplace p))).fderiv

theorem derivative_motion {F : ℝ → Pair → Pair} {t : ℝ} {p : Plane}
    (h : DifferentiableAt ℝ (F t) (c.unplace p)) :
    fderiv ℝ (c.motion F t) p = c.conjugate (fderiv ℝ (F t) (c.unplace p)) :=
  ((c.hasFDerivAt_place _).comp p (h.hasFDerivAt.comp p (c.hasFDerivAt_unplace p))).fderiv

theorem determinant_conjugate (L : Pair →L[ℝ] Pair) :
    (c.conjugate L).toLinearMap.det=L.toLinearMap.det :=
  LinearMap.det_conj L.toLinearMap c.linear.toLinearEquiv

theorem determinant_motion {F : ℝ → Pair → Pair} {t : ℝ} (h : Differentiable ℝ (F t))
    (det : ∀ z, (fderiv ℝ (F t) z).toLinearMap.det=1) (p : Plane) :
    (fderiv ℝ (c.motion F t) p).toLinearMap.det=1 := by
  rw [c.derivative_motion (h _),c.determinant_conjugate,det]

theorem field_zero {v : Pair → Pair} {p : Plane} (h : v (c.unplace p)=0) :
    c.field v p=0 := by simp only [field,h,map_zero]

theorem motion_fixed {F : ℝ → Pair → Pair} {t : ℝ} {p : Plane} (h : F t (c.unplace p)=c.unplace p) :
    c.motion F t p=p := by simp [motion,h]

end Superexponential.Smoothing.AffineRect.Chart
