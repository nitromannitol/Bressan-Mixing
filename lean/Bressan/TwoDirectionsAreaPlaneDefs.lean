import Bressan.TwoDirectionsAreaDefs
import Bressan.TwoDirectionsIncrementsDefs

/-! # Half-plane shifts and their crossing graphs -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Bressan.TwoDirections

/-- A signed translation of the closed half-plane to the right of, or above, a cut. -/
inductive HalfPlaneShear
  | vertical (cut jump : ℝ)
  | horizontal (cut jump : ℝ)

def HalfPlaneShear.map : HalfPlaneShear → ℝ × ℝ → ℝ × ℝ
  | .vertical p s, z => (z.1, z.2 + if p ≤ z.1 then s else 0)
  | .horizontal q t, z => (z.1 + (if q ≤ z.2 then t else 0), z.2)

def HalfPlaneShear.vertJump : HalfPlaneShear → ℝ
  | .vertical _ s => s
  | .horizontal _ _ => 0

def HalfPlaneShear.horizJump : HalfPlaneShear → ℝ
  | .vertical _ _ => 0
  | .horizontal _ t => t

def HalfPlaneShear.cut : HalfPlaneShear → ℝ
  | .vertical p _ | .horizontal p _ => p

abbrev PlaneWord := List HalfPlaneShear

namespace PlaneWord

def trajectory (w : PlaneWord) (i : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (w.take i).foldl (fun x s => s.map x) z

def verticalMass (w : PlaneWord) : ℝ := ∑ i : Fin w.length, |w[i].vertJump|

def horizontalMass (w : PlaneWord) : ℝ := ∑ i : Fin w.length, |w[i].horizJump|

def vertBand (w : PlaneWord) (z : ℝ × ℝ) (d : ℝ) : ℝ :=
  ∑ i : Fin w.length, if |(w.trajectory i z).1 - w[i].cut| ≤ d then |w[i].vertJump| else 0

def horizBand (w : PlaneWord) (z : ℝ × ℝ) (e : ℝ) : ℝ :=
  ∑ j : Fin w.length, if |(w.trajectory j z).2 - w[j].cut| ≤ e then |w[j].horizJump| else 0

/-- Planar starting points satisfying the two band inequalities (2). -/
def witnesses (w : PlaneWord) (c : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ d > 0, ∃ e > 0, e ≤ c * w.vertBand z d ∧ d ≤ c * w.horizBand z e}

/-- The coefficients in the tested first coordinate in (8). Indices with zero horizontal weight
leave the sum unchanged. -/
def rowCoeff (w : PlaneWord) (i j : Fin w.length) : ℝ :=
  |w[j].horizJump| + if j < i then w[j].horizJump else 0

/-- The coefficients in the tested second coordinate in (8). -/
def colCoeff (w : PlaneWord) (j i : Fin w.length) : ℝ :=
  |w[i].vertJump| - if i < j then w[i].vertJump else 0

end PlaneWord

/-- The ramp is zero up to the origin and one from `η` onward. -/
def ramp (η x : ℝ) : ℝ := min 1 (max 0 (x / η))

namespace PlaneWord
abbrev Centers (w : PlaneWord) := Fin w.length → Fin w.length → ℝ

def rowGraph (w : PlaneWord) (η : ℝ) (W : w.Centers) (i : Fin w.length) (v : ℝ) : ℝ :=
  w[i].cut - ∑ j, w.rowCoeff i j * ramp η (v - W i j)

def colGraph (w : PlaneWord) (η : ℝ) (U : w.Centers) (j : Fin w.length) (u : ℝ) : ℝ :=
  w[j].cut + ∑ i, w.colCoeff j i * ramp η (u - U i j)

def Crossings (w : PlaneWord) (η : ℝ) (U W : w.Centers) : Prop :=
  ∀ i j, U i j = w.rowGraph η W i (W i j) ∧ W i j = w.colGraph η U j (U i j)

/-- The weighted sum `a` of the vertical decisions. -/
def verticalRamp (w : PlaneWord) (η : ℝ) (W : w.Centers) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin w.length, |w[i].vertJump| * ramp η (z.1 - w.rowGraph η W i z.2)

/-- The weighted sum `b` of the horizontal decisions. -/
def horizontalRamp (w : PlaneWord) (η : ℝ) (U : w.Centers) (z : ℝ × ℝ) : ℝ :=
  ∑ j : Fin w.length, |w[j].horizJump| * ramp η (z.2 - w.colGraph η U j z.1)

/-- The initial point `P(u,v)=(u+b,v-a)` proposed by the ramps. -/
def parameterMap (w : PlaneWord) (η : ℝ) (U W : w.Centers) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + w.horizontalRamp η U z, z.2 - w.verticalRamp η W z)


end PlaneWord
end Bressan.TwoDirections
