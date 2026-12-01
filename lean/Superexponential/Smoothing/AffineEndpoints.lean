import Superexponential.Smoothing.AffineMotion
import Superexponential.Smoothing.SmoothRectangles

/-! Pointwise identification of the conjugated ideal rotations, including
points on the rectangle boundary, and exact scaling of the exceptional area.

Adapted from `lean/Bressan/AffineEndpoints.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.AffineRect.Chart
open Set MeasureTheory
variable (c : Chart)

def left := c.center 0-c.a
def right := c.center 0+c.a
def bottom := c.center 1-c.b
def top := c.center 1+c.b

theorem mem_rect_place (z : Pair) : coord (c.place z) ∈ Smooth.rect c.left c.right c.bottom c.top ↔
    z ∈ Smooth.rect (-1) 1 (-1) 1 := by
  rw [c.coord_place,Smooth.mem_rect,Smooth.mem_rect]
  dsimp [left,right,bottom,top]
  have xlo : c.center 0-c.a<c.center 0+z.1*c.a ↔ -1<z.1 := by
    rw [← (mul_lt_mul_iff_left₀ c.ha : (-1:ℝ)*c.a < z.1*c.a ↔ -1<z.1)]
    constructor <;> intro h <;> linarith
  have xhi : c.center 0+z.1*c.a<c.center 0+c.a ↔ z.1<1 := by
    rw [← (mul_lt_mul_iff_left₀ c.ha : z.1*c.a < 1*c.a ↔ z.1<1)]; simp
  have ylo : c.center 1-c.b<c.center 1+z.2*c.b ↔ -1<z.2 := by
    rw [← (mul_lt_mul_iff_left₀ c.hb : (-1:ℝ)*c.b < z.2*c.b ↔ -1<z.2)]
    constructor <;> intro h <;> linarith
  have yhi : c.center 1+z.2*c.b<c.center 1+c.b ↔ z.2<1 := by
    rw [← (mul_lt_mul_iff_left₀ c.hb : z.2*c.b < 1*c.b ↔ z.2<1)]; simp
  rw [xlo,xhi,ylo,yhi]

theorem halfTurn_conjugate (z : Pair) :
    coord (c.place (Smooth.halfTurn (-1) 1 (-1) 1 z)) =
      Smooth.halfTurn c.left c.right c.bottom c.top (coord (c.place z)) := by
  by_cases h : z ∈ Smooth.rect (-1) 1 (-1) 1
  · rw [Smooth.halfTurn_of_mem h,Smooth.halfTurn_of_mem ((c.mem_rect_place z).mpr h),c.coord_place,c.coord_place]
    apply Prod.ext <;> dsimp [left,right,bottom,top] <;> ring
  · rw [Smooth.halfTurn_of_not_mem h,Smooth.halfTurn_of_not_mem (fun t => h ((c.mem_rect_place z).mp t))]

theorem quarterTurn_conjugate (sq : c.a=c.b) (z : Pair) :
    coord (c.place (Smooth.quarterTurn (-1) (-1) 2 z)) =
      Smooth.quarterTurn c.left c.bottom (2*c.a) (coord (c.place z)) := by
  have xr : c.left+2*c.a=c.right := by unfold left right; ring
  have yr : c.bottom+2*c.a=c.top := by unfold bottom top; rw [sq]; ring
  have ww : (-1:ℝ)+2=1 := by norm_num
  unfold Smooth.quarterTurn
  rw [ww,xr,yr]
  by_cases h : z ∈ Smooth.rect (-1) 1 (-1) 1
  · rw [if_pos h,if_pos ((c.mem_rect_place z).mpr h),c.coord_place,c.coord_place]
    apply Prod.ext <;> dsimp [left,bottom] <;> rw [sq] <;> ring
  · rw [if_neg h,if_neg (fun t => h ((c.mem_rect_place z).mp t))]

theorem half_endpoint {F : ℝ → Pair → Pair} {E : Set Pair}
    (agree : ∀ z ∉ E, F 1 z=Smooth.halfTurn (-1) 1 (-1) 1 z) {p : Plane} (good : p ∉ c.unplace ⁻¹' E) :
    coord (c.motion F 1 p)=Smooth.halfTurn c.left c.right c.bottom c.top (coord p) := by
  unfold motion
  rw [agree _ good,c.halfTurn_conjugate,c.place_unplace]

theorem quarter_endpoint {F : ℝ → Pair → Pair} {E : Set Pair} (sq : c.a=c.b)
    (agree : ∀ z ∉ E, F 1 z=Smooth.quarterTurn (-1) (-1) 2 z) {p : Plane} (good : p ∉ c.unplace ⁻¹' E) :
    coord (c.motion F 1 p)=Smooth.quarterTurn c.left c.bottom (2*c.a) (coord p) := by
  unfold motion
  rw [agree _ good,c.quarterTurn_conjugate sq,c.place_unplace]

end Superexponential.Smoothing.AffineRect.Chart
