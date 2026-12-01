import Superexponential.AppendixFields
import Superexponential.Smoothing.ShearFlow

/-!
# Periodic functions of the plane along coordinate lines

Tools for the proof of Lemma A.1 for shifts: the point `pt x y` of the plane with coordinates
`(x, y)`, the partial derivatives along the coordinate lines of a smooth `ℤ²`-periodic function,
and the fundamental theorem of calculus for them. A periodic function integrates to zero over a
vertical period against its vertical derivative, and over `[a, b] × [0, 1]` against its horizontal
derivative to the difference of its values on the two sides.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential

/-- The point of the plane with coordinates `(x, y)`. -/
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

theorem pt_add_lattice_fst (x y : ℝ) : pt (x + 1) y = pt x y + lattice ![1, 0] := by
  ext i; fin_cases i <;> simp [pt, lattice]

theorem pt_add_lattice_snd (x y : ℝ) : pt x (y + 1) = pt x y + lattice ![0, 1] := by
  ext i; fin_cases i <;> simp [pt, lattice]

theorem hasDerivAt_pt_fst (y x : ℝ) : HasDerivAt (fun x => pt x y) (pt 1 0) x := by
  have : (fun x => pt x y) = fun x => x • pt 1 0 + pt 0 y := by
    funext x; ext i; fin_cases i <;> simp [pt]
  rw [this]
  simpa using ((hasDerivAt_id x).smul_const (pt 1 0)).add_const (pt 0 y)

theorem hasDerivAt_pt_snd (x y : ℝ) : HasDerivAt (fun y => pt x y) (pt 0 1) y := by
  have : (fun y => pt x y) = fun y => y • pt 0 1 + pt x 0 := by
    funext y; ext i; fin_cases i <;> simp [pt]
  rw [this]
  simpa using ((hasDerivAt_id y).smul_const (pt 0 1)).add_const (pt x 0)

theorem continuous_pt : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) := by
  have : (fun q : ℝ × ℝ => pt q.1 q.2) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

variable {u : Plane → ℝ}

/-- Partial derivative along the first coordinate. -/
theorem hasDerivAt_fst (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun x => u (pt x y)) (fderiv ℝ u (pt x y) (pt 1 0)) x :=
  ((hu.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
    (hasDerivAt_pt_fst y x)

/-- Partial derivative along the second coordinate. -/
theorem hasDerivAt_snd (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun y => u (pt x y)) (fderiv ℝ u (pt x y) (pt 0 1)) y :=
  ((hu.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
    (hasDerivAt_pt_snd x y)

theorem continuous_fderiv_apply (hu : ContDiff ℝ ∞ u) (v : Plane) :
    Continuous (fun p : Plane => fderiv ℝ u p v) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

theorem continuous_partial (hu : ContDiff ℝ ∞ u) (v : Plane) :
    Continuous (fun q : ℝ × ℝ => fderiv ℝ u (pt q.1 q.2) v) :=
  ((hu.continuous_fderiv (by decide)).comp continuous_pt).clm_apply continuous_const

/-- The derivative of a periodic function is periodic. -/
theorem fderiv_periodic (hu : ∀ p k, u (p + lattice k) = u p) (p : Plane) (k : Fin 2 → ℤ) :
    fderiv ℝ u (p + lattice k) = fderiv ℝ u p := by
  have : (fun q => u (q + lattice k)) = u := funext fun q => hu q k
  rw [← fderiv_comp_add_right, this]

theorem partial_periodic_fst (hu : ∀ p k, u (p + lattice k) = u p) (v : Plane) (x y : ℝ) :
    fderiv ℝ u (pt (x + 1) y) v = fderiv ℝ u (pt x y) v := by
  rw [pt_add_lattice_fst, fderiv_periodic hu]

theorem partial_periodic_snd (hu : ∀ p k, u (p + lattice k) = u p) (v : Plane) (x y : ℝ) :
    fderiv ℝ u (pt x (y + 1)) v = fderiv ℝ u (pt x y) v := by
  rw [pt_add_lattice_snd, fderiv_periodic hu]

/-- A periodic function integrates to zero against its vertical derivative over a period. -/
theorem integral_partial_snd (hu : ContDiff ℝ ∞ u) (hper : ∀ p k, u (p + lattice k) = u p)
    (x : ℝ) : ∫ y in (0 : ℝ)..1, fderiv ℝ u (pt x y) (pt 0 1) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_snd hu x y)
    (((continuous_partial hu _).comp (Continuous.prodMk_right x)).intervalIntegrable _ _)]
  have := hper (pt x 0) ![0, 1]
  rw [← pt_add_lattice_snd, zero_add] at this
  rw [this, sub_self]

/-- A periodic function integrates against its horizontal derivative to the difference of its
values on the two sides. -/
theorem integral_partial_fst (hu : ContDiff ℝ ∞ u) (a b y : ℝ) :
    ∫ x in a..b, fderiv ℝ u (pt x y) (pt 1 0) = u (pt b y) - u (pt a y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_fst hu x y)
    (((continuous_partial hu _).comp (Continuous.prodMk_left y)).intervalIntegrable _ _)

end Superexponential
