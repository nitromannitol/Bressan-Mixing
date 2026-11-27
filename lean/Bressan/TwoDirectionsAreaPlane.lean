import Bressan.FiniteCrossings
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

/-- Planar starting points satisfying (4). -/
def witnesses (w : PlaneWord) (c : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ d > 0, ∃ e > 0, e ≤ c * w.vertBand z d ∧ d ≤ c * w.horizBand z e}

/-- The coefficients in the tested first coordinate in (6). Indices with zero horizontal weight
leave the sum unchanged. -/
def rowCoeff (w : PlaneWord) (i j : Fin w.length) : ℝ :=
  |w[j].horizJump| + if j < i then w[j].horizJump else 0

/-- The coefficients in the tested second coordinate in (6). -/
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

/-- For the one-sided ramp, the graph centers satisfy the crossing equations (7). -/
theorem exists_crossings (w : PlaneWord) {η : ℝ} (hη : 0 < η) :
    ∃ U W : w.Centers, w.Crossings η U W := by
  classical
  refine Bressan.FiniteCrossings.exists_centers _ _ _ _ ?_ ?_ (ramp η) ?_ ?_ ?_ ?_
  · intro i j
    unfold rowCoeff
    split_ifs
    · linarith [neg_abs_le w[j].horizJump]
    · simp
  · intro j i
    unfold colCoeff
    split_ifs
    · exact sub_nonneg.mpr (le_abs_self _)
    · simp
  · unfold ramp
    fun_prop
  · intro x y h
    exact min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right h hη.le))
  · intro x
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · intro t ht
    simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hη.le)]

/-- The weighted sum `a` of the vertical decisions. -/
def verticalRamp (w : PlaneWord) (η : ℝ) (W : w.Centers) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin w.length, |w[i].vertJump| * ramp η (z.1 - w.rowGraph η W i z.2)

/-- The weighted sum `b` of the horizontal decisions. -/
def horizontalRamp (w : PlaneWord) (η : ℝ) (U : w.Centers) (z : ℝ × ℝ) : ℝ :=
  ∑ j : Fin w.length, |w[j].horizJump| * ramp η (z.2 - w.colGraph η U j z.1)

/-- The derivative signs and the three integrals in (8). -/
theorem crossing_integrals (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers) :
    let a := w.verticalRamp η W
    let b := w.horizontalRamp η U
    (∃ C : ℝ≥0, LipschitzWith C a ∧ LipschitzWith C b) ∧
      (∀ z, a z ∈ Icc 0 w.verticalMass ∧ b z ∈ Icc 0 w.horizontalMass) ∧
      (∀ᵐ z, 0 ≤ partialU a z ∧ 0 ≤ partialV a z ∧ partialU b z ≤ 0 ∧ 0 ≤ partialV b z) ∧
      Integrable (partialV a) ∧ Integrable (fun z => -partialU b z) ∧
      Integrable (jacobianDensity a b) ∧
      (∫ z, partialV a z) = (∑ i, ∑ j, |w[i].vertJump| * w.rowCoeff i j) ∧
      (∫ z, -partialU b z) = (∑ j, ∑ i, |w[j].horizJump| * w.colCoeff j i) ∧
      (∫ z, jacobianDensity a b z) = w.verticalMass * w.horizontalMass := by sorry

/-- The initial point `P(u,v)=(u+b,v-a)` proposed by the ramps. -/
def parameterMap (w : PlaneWord) (η : ℝ) (U W : w.Centers) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + w.horizontalRamp η U z, z.2 - w.verticalRamp η W z)

/-- The parametrization is onto and satisfies the image area bound (11). -/
theorem parameterMap_area (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers) :
    Function.Surjective (w.parameterMap η U W) ∧
    ∀ D : Set (ℝ × ℝ), MeasurableSet D →
      volume (w.parameterMap η U W '' D) ≤
        volume D + ENNReal.ofReal (5 * w.verticalMass * w.horizontalMass) := by sorry

/-- Away from an exceptional set of area at most `32 VH` plus the strips (9), all cuts within
the tested radii contribute their weights to the increments of the two ramps. -/
theorem exists_exceptional_set (w : PlaneWord) {η : ℝ} (hη : 0 < η)
    {U W : w.Centers} (hUW : w.Crossings η U W) (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      volume D ≤ ENNReal.ofReal (32 * w.verticalMass * w.horizontalMass +
        8 * R * η * ((w.length : ℝ) + (w.length : ℝ)^2)) ∧
      ∀ p ∈ (Icc (-R) R ×ˢ Icc (-R) R) \ D, ∀ d > η, ∀ e > η,
        w.vertBand (w.parameterMap η U W p) d ≤
          w.verticalRamp η W (p.1 + 3*d, p.2) - w.verticalRamp η W (p.1 - 3*d, p.2) ∧
        w.horizBand (w.parameterMap η U W p) e ≤
          w.horizontalRamp η U (p.1, p.2 + 3*e) - w.horizontalRamp η U (p.1, p.2 - 3*e) := by sorry

/-- The area estimate for finitely many signed half-plane shifts. -/
theorem measure_witnesses_le (w : PlaneWord) {c : ℝ} (hc : 0 < c) :
    let k := 6*c
    volume (w.witnesses c) ≤ ENNReal.ofReal
      ((37 + 48*k + 16*k^2) * w.verticalMass * w.horizontalMass) := by sorry

end PlaneWord
end Bressan.TwoDirections
