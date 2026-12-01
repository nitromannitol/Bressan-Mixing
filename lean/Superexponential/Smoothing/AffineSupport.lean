import Superexponential.Smoothing.AffineEndpoints
import Superexponential.Smoothing.PeriodicMotion

/-! A closed reference support separated from the square boundary produces
the positive fundamental-cell margin needed by periodization.

Adapted from `lean/Bressan/AffineSupport.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.AffineRect.Chart
open Set MeasureTheory
variable (c : Chart)

def inner (r : ℝ) : Set Pair := Icc (-r) r ×ˢ Icc (-r) r
def lowMargin (r : ℝ) := min (c.center 0-r*c.a) (c.center 1-r*c.b)
def highMargin (r : ℝ) := max (c.center 0+r*c.a) (c.center 1+r*c.b)

theorem place_inner {r : ℝ} {z : Pair} (hz : z ∈ inner r) (i : Fin 2) :
    c.place z i ∈ Icc (c.lowMargin r) (c.highMargin r) := by
  have xx : c.place z 0=c.center 0+z.1*c.a := congrArg Prod.fst (c.coord_place z)
  have yy : c.place z 1=c.center 1+z.2*c.b := congrArg Prod.snd (c.coord_place z)
  have bound (x s a : ℝ) (ha : 0<a) (hx : x ∈ Icc (-r) r) :
      s-r*a ≤ s+x*a ∧ s+x*a ≤ s+r*a := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx.1 ha.le, mul_le_mul_of_nonneg_right hx.2 ha.le]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [xx]
    have b := bound _ (c.center 0) _ c.ha hz.1
    exact ⟨(min_le_left _ _).trans b.1,b.2.trans (le_max_left _ _)⟩
  · rw [yy]
    have b := bound _ (c.center 1) _ c.hb hz.2
    exact ⟨(min_le_right _ _).trans b.1,b.2.trans (le_max_right _ _)⟩

theorem margins {r : ℝ} (r0 : 0≤r) (r1 : r<1)
    (xl : 0≤c.left) (xr : c.right≤1) (yb : 0≤c.bottom) (yt : c.top≤1) :
    0<c.lowMargin r ∧ c.lowMargin r≤c.highMargin r ∧ c.highMargin r<1 := by
  unfold left right bottom top at *
  have ax := mul_lt_mul_of_pos_right r1 c.ha
  have by' := mul_lt_mul_of_pos_right r1 c.hb
  unfold lowMargin highMargin
  refine ⟨lt_min (by linarith) (by linarith),?_,max_lt (by linarith) (by linarith)⟩
  exact (min_le_left _ _).trans ((show c.center 0-r*c.a ≤ c.center 0+r*c.a by
    nlinarith [mul_nonneg r0 c.ha.le]).trans (le_max_left _ _))

theorem support_field {r : ℝ} {v : Pair → Pair} (hv : ∀ z ∉ inner r,v z=0) :
    Periodization.supported (c.lowMargin r) (c.highMargin r) (fun _ : ℝ => c.field v) := by
  intro _ p i outside
  apply c.field_zero
  apply hv
  intro h
  exact outside (by simpa using c.place_inner h i)

theorem support_motion {r : ℝ} {F : ℝ → Pair → Pair} (hF : ∀ t z, z ∉ inner r → F t z=z) :
    Periodization.supported (c.lowMargin r) (c.highMargin r) (Periodization.displacement (c.motion F)) := by
  intro t p i outside
  apply sub_eq_zero.mpr
  apply c.motion_fixed
  apply hF
  intro h
  exact outside (by simpa using c.place_inner h i)

end Superexponential.Smoothing.AffineRect.Chart
