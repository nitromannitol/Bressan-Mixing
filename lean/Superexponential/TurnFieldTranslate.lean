import Mathlib

/-!
# Integrals of doubly periodic functions over translated unit cells

For a bounded measurable function `f : ℝ × ℝ → ℝ` with `f (x + 1, y) = f (x, y)` and
`f (x, y + 1) = f (x, y)`, the integral over `[0, 1)²` equals the integral over any translate
`c + [-1/2, 1/2)²` of the unit cell (`cell_translate`).
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnSlices

theorem shift1 (g : ℝ → ℝ) (hp : Function.Periodic g 1) (c : ℝ) :
    ∫ y in Ico (0 : ℝ) 1, g y = ∫ y in Ico (-(1 / 2 : ℝ)) (1 / 2), g (c + y) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_add_left (fun y => g y) c]
  have := hp.intervalIntegral_add_eq (c + -(1 / 2)) 0
  rw [show c + 1 / 2 = c + -(1 / 2) + 1 by ring, this, zero_add]

theorem integrableOn_bdd {f : ℝ × ℝ → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    {s : Set (ℝ × ℝ)} (hs : (volume : Measure (ℝ × ℝ)) s ≠ ⊤) : IntegrableOn f s :=
  Measure.integrableOn_of_bounded hs hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)

theorem volume_cell_ne_top (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Ico a (a + 1) ×ˢ Ico b (b + 1)) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top


/-- The integral of a bounded measurable doubly periodic function over the unit cell `[0, 1)²`
equals its integral over the translate `c + [-1/2, 1/2)²`. -/
theorem cell_translate {f : ℝ × ℝ → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (h1 : ∀ x y, f (x + 1, y) = f (x, y)) (h2 : ∀ x y, f (x, y + 1) = f (x, y)) (c : ℝ × ℝ) :
    ∫ y in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f y =
      ∫ y in Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2), f (c + y) := by
  have hI : IntegrableOn f (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :=
    integrableOn_bdd hm hb (by simpa using volume_cell_ne_top 0 0)
  have hJ : IntegrableOn (fun y => f (c + y))
      (Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2)) :=
    integrableOn_bdd (hm.comp (measurable_const.add measurable_id)) (fun y => hb _)
      (by have := volume_cell_ne_top (-(1 / 2)) (-(1 / 2)); norm_num at this; exact this)
  have e1 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) f
    (by rwa [← Measure.volume_eq_prod] : IntegrableOn f (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
      (volume.prod volume))
  have e2 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun y => f (c + y))
    (by rwa [← Measure.volume_eq_prod] : IntegrableOn (fun y => f (c + y))
      (Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2)) (volume.prod volume))
  rw [← Measure.volume_eq_prod] at e1 e2
  rw [e1, e2]
  have step1 : ∀ x, ∫ y in Ico (0 : ℝ) 1, f (x, y) =
      ∫ y in Ico (-(1 / 2 : ℝ)) (1 / 2), f (x, c.2 + y) := fun x =>
    shift1 (fun y => f (x, y)) (fun y => h2 x y) c.2
  simp_rw [step1]
  have hp : Function.Periodic (fun x => ∫ y in Ico (-(1 / 2 : ℝ)) (1 / 2), f (x, c.2 + y)) 1 := by
    intro x
    simp only [h1]
  rw [shift1 _ hp c.1]
  rfl

end Superexponential.TurnSlices
