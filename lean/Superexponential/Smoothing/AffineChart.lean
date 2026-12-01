import Superexponential.Smoothing.Base
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Coordinate and area changes for the affine image of the reference square.

Adapted from `lean/Bressan/AffineChart.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory
open scoped ContDiff

abbrev Pair := ℝ × ℝ

def coord : Plane ≃L[ℝ] Pair :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem coord_apply (p : Plane) : coord p = (p 0,p 1) := rfl

theorem coord_preserving : MeasurePreserving coord volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem coord_symm_preserving : MeasurePreserving coord.symm volume volume :=
  MeasurePreserving.symm coord.toHomeomorph.toMeasurableEquiv coord_preserving

/-- The half-widths of the physical rectangle are a and b. -/
structure Chart where
  center : Plane
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace Chart
variable (c : Chart)

def diag : Pair ≃L[ℝ] Pair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1*c.a,z.2*c.b)
      invFun := fun z => (z.1/c.a,z.2/c.b)
      left_inv := by intro z; ext <;> simp [c.ha.ne',c.hb.ne']
      right_inv := by intro z; ext <;> simp [c.ha.ne',c.hb.ne']
      map_add' := by intro z w; ext <;> simp [add_mul]
      map_smul' := by intro r z; ext <;> simp [mul_assoc] }

def linear : Pair ≃L[ℝ] Plane := c.diag.trans coord.symm

def place (z : Pair) : Plane := c.center+c.linear z

def unplace (p : Plane) : Pair := c.linear.symm (p-c.center)

@[simp] theorem unplace_place (z : Pair) : c.unplace (c.place z) = z := by
  simp [place,unplace]

@[simp] theorem place_unplace (p : Plane) : c.place (c.unplace p) = p := by
  simp [place,unplace]

theorem place_bijective : Function.Bijective c.place :=
  ⟨(show Function.LeftInverse c.unplace c.place from c.unplace_place).injective,
    (show Function.RightInverse c.unplace c.place from c.place_unplace).surjective⟩

theorem coord_linear (z : Pair) : coord (c.linear z) = (z.1*c.a,z.2*c.b) :=
  coord.apply_symm_apply _

theorem coord_place (z : Pair) : coord (c.place z) =
    (c.center 0+z.1*c.a,c.center 1+z.2*c.b) := by rw [place,map_add,coord_linear]; rfl

theorem unplace_apply (p : Plane) : c.unplace p =
    ((p 0-c.center 0)/c.a,(p 1-c.center 1)/c.b) := rfl

theorem hasFDerivAt_place (z : Pair) : HasFDerivAt c.place (c.linear : Pair →L[ℝ] Plane) z :=
  c.linear.hasFDerivAt.const_add c.center

theorem hasFDerivAt_unplace (p : Plane) : HasFDerivAt c.unplace (c.linear.symm : Plane →L[ℝ] Pair) p := by
  change HasFDerivAt (fun x : Plane => c.linear.symm (x-c.center)) _ p
  convert! (c.linear.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c.center)) using 1

theorem smooth_place : ContDiff ℝ ∞ c.place := contDiff_const.add c.linear.contDiff

theorem smooth_unplace : ContDiff ℝ ∞ c.unplace := c.linear.symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- On the reference square the physical area is multiplied by a*b. -/
theorem unplace_preserving : MeasurePreserving c.unplace volume (ENNReal.ofReal (c.a*c.b) • volume) := by
  let fx := fun x : ℝ => x/c.a
  let fy := fun y : ℝ => y/c.b
  have scale (s : ℝ) (hs : 0<s) : MeasurePreserving (fun x : ℝ => x/s) volume (ENNReal.ofReal s • volume) := by
    refine ⟨measurable_id.div_const s,?_⟩
    simpa [div_eq_mul_inv,abs_of_pos hs] using Real.map_volume_mul_right (inv_pos.mpr hs).ne'
  have law := (scale c.a c.ha).prod (scale c.b c.hb)
  have prodlaw : ((ENNReal.ofReal c.a) • (volume : Measure ℝ)).prod ((ENNReal.ofReal c.b) • volume) =
      ENNReal.ofReal (c.a*c.b) • (volume : Measure Pair) := by
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,ENNReal.ofReal_mul c.ha.le]
    rfl
  rw [prodlaw] at law
  have shift : MeasurePreserving (fun p : Plane => p-c.center) volume volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-c.center))
  exact law.comp (coord_preserving.comp shift)

theorem volume_unplace_preimage {E : Set Pair} (hE : MeasurableSet E) :
    volume (c.unplace ⁻¹' E) = ENNReal.ofReal (c.a*c.b) * volume E :=
  c.unplace_preserving.measure_preimage hE.nullMeasurableSet

theorem volume_image {E : Set Pair} (hE : MeasurableSet E) :
    volume (c.place '' E) = ENNReal.ofReal (c.a*c.b) * volume E := by
  have eq : c.place '' E = c.unplace ⁻¹' E := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      change c.unplace (c.place z) ∈ E; rwa [unplace_place]
    · intro hp; exact ⟨c.unplace p,hp,c.place_unplace p⟩
  rw [eq,c.volume_unplace_preimage hE]

end Chart
end Superexponential.Smoothing.AffineRect
