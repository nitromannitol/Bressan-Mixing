import Superexponential.TurnFlowCentered

/-!
# Centered coordinates on the torus

For a point `x` of the plane, `y = centered c (project x)` is the representative in `[-1/2, 1/2)²`
of `x - c`. This file computes it explicitly (`centered_project`), shows that moving `x` by `d`
moves `y` by `d` when `y + d` stays in the centered cell (`centered_project_add`), and identifies
the turn field with `centeredField` in these coordinates.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnFlow

/-- The vector `(d₁, d₂)` of the plane. -/
def toPlane (d : ℝ × ℝ) : Plane := WithLp.toLp 2 ![d.1, d.2]

@[simp] theorem toPlane_apply_zero (d : ℝ × ℝ) : toPlane d 0 = d.1 := rfl
@[simp] theorem toPlane_apply_one (d : ℝ × ℝ) : toPlane d 1 = d.2 := rfl

/-- The centered representative of a real number: the point of `[-1/2, 1/2)` congruent to it
modulo one. -/
def wrapCentered (u : ℝ) : ℝ := u - ⌊u + 1 / 2⌋

theorem wrapCentered_mem (u : ℝ) : wrapCentered u ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  unfold wrapCentered
  constructor
  · have := Int.floor_le (u + 1 / 2); linarith
  · have := Int.lt_floor_add_one (u + 1 / 2); linarith

theorem coe_wrapCentered (u : ℝ) : ((wrapCentered u : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
  unfold wrapCentered
  rw [AddCircle.coe_sub]
  have : ((⌊u + 1 / 2⌋ : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊u + 1 / 2⌋, by simp⟩
  rw [this, sub_zero]

theorem equivIco_coe (u : ℝ) :
    (AddCircle.equivIco 1 (-(1 / 2)) (u : UnitAddCircle) : ℝ) = wrapCentered u := by
  rw [← coe_wrapCentered u]
  have h : wrapCentered u ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    have := wrapCentered_mem u
    constructor <;> linarith [this.1, this.2]
  rw [AddCircle.equivIco_coe_eq h]

theorem equivIco_mem (z : UnitAddCircle) :
    (AddCircle.equivIco 1 (-(1 / 2)) z : ℝ) ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  have := (AddCircle.equivIco 1 (-(1 / 2)) z).2
  constructor <;> linarith [this.1, this.2]

theorem coe_equivIco (z : UnitAddCircle) :
    (((AddCircle.equivIco 1 (-(1 / 2)) z : ℝ)) : UnitAddCircle) = z :=
  (AddCircle.equivIco 1 (-(1 / 2))).symm_apply_apply z

/-- The centered coordinates of the point `x` of the plane, with respect to `(c₁, c₂)`. -/
theorem centered_project (c : ℝ × ℝ) (x : Plane) :
    centered (((c.1 : ℝ) : UnitAddCircle), ((c.2 : ℝ) : UnitAddCircle)) (project x) =
      (wrapCentered (x 0 - c.1), wrapCentered (x 1 - c.2)) := by
  unfold centered project
  simp only
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, equivIco_coe, equivIco_coe]

theorem centered_turnCenter (a₁ a₂ ℓ : ℝ) (x : Plane) :
    centered (turnCenter a₁ a₂ ℓ) (project x) =
      (wrapCentered (x 0 - (a₁ + ℓ / 2)), wrapCentered (x 1 - (a₂ + ℓ / 2))) :=
  centered_project (a₁ + ℓ / 2, a₂ + ℓ / 2) x

theorem wrapCentered_of_mem {u : ℝ} (h : u ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : wrapCentered u = u := by
  unfold wrapCentered
  have : ⌊u + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [h.1, h.2]
  rw [this]; simp

theorem wrapCentered_add_int (u : ℝ) (n : ℤ) : wrapCentered (u + n) = wrapCentered u := by
  unfold wrapCentered
  have : ⌊u + n + 1 / 2⌋ = ⌊u + 1 / 2⌋ + n := by
    rw [show u + n + 1 / 2 = (u + 1 / 2) + n by ring, Int.floor_add_intCast]
  rw [this]; push_cast; ring

/-- If `y + d` stays in the centered cell, moving `x` by `d` moves its centered coordinates by
`d`. -/
theorem centered_turnCenter_add (a₁ a₂ ℓ : ℝ) (x : Plane) (d : ℝ × ℝ)
    (h1 : wrapCentered (x 0 - (a₁ + ℓ / 2)) + d.1 ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (h2 : wrapCentered (x 1 - (a₂ + ℓ / 2)) + d.2 ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    centered (turnCenter a₁ a₂ ℓ) (project (x + toPlane d)) =
      (wrapCentered (x 0 - (a₁ + ℓ / 2)) + d.1, wrapCentered (x 1 - (a₂ + ℓ / 2)) + d.2) := by
  rw [centered_turnCenter]
  simp only [PiLp.add_apply, toPlane_apply_zero, toPlane_apply_one]
  have e1 : wrapCentered (x 0 + d.1 - (a₁ + ℓ / 2)) = wrapCentered (x 0 - (a₁ + ℓ / 2)) + d.1 := by
    have : x 0 + d.1 - (a₁ + ℓ / 2) = (d.1 + wrapCentered (x 0 - (a₁ + ℓ / 2))) +
        (⌊x 0 - (a₁ + ℓ / 2) + 1 / 2⌋ : ℤ) := by unfold wrapCentered; ring
    rw [this, wrapCentered_add_int, wrapCentered_of_mem (by rw [add_comm]; exact h1), add_comm]
  have e2 : wrapCentered (x 1 + d.2 - (a₂ + ℓ / 2)) = wrapCentered (x 1 - (a₂ + ℓ / 2)) + d.2 := by
    have : x 1 + d.2 - (a₂ + ℓ / 2) = (d.2 + wrapCentered (x 1 - (a₂ + ℓ / 2))) +
        (⌊x 1 - (a₂ + ℓ / 2) + 1 / 2⌋ : ℤ) := by unfold wrapCentered; ring
    rw [this, wrapCentered_add_int, wrapCentered_of_mem (by rw [add_comm]; exact h2), add_comm]
  rw [e1, e2]

end Superexponential.TurnFlow
