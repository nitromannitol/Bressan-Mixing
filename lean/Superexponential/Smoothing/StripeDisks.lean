import Superexponential.Smoothing.BandsColor
import Superexponential.Smoothing.ShearFlow
import Superexponential.Smoothing.RepairLift

/-! The exact stripe pattern occupies half of every aligned grid square.

Adapted from `lean/Bressan/StripeDisks.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
namespace Superexponential.Smoothing

def stripeSet (h : ℝ) : Set Plane := {p | Bands.stripe (h/2) (p 1)}

private theorem stripe_on_row {h y : ℝ} (hh : 0 < h) (j : ℤ)
    (hy : y ∈ Ico ((j:ℝ)*h) ((j:ℝ)*h+h)) :
    Bands.stripe (h/2) y ↔ y < (j:ℝ)*h+h/2 := by
  have hp : 0 < h/2 := by linarith
  by_cases lower : y < (j:ℝ)*h+h/2
  · have row : ⌊y/(h/2)⌋ = 2*j := Int.floor_eq_iff.mpr ⟨by
      rw [le_div_iff₀ hp]; push_cast; linarith [hy.1], by
      rw [div_lt_iff₀ hp]; push_cast; nlinarith⟩
    simp [Bands.stripe,row,lower]
  · have row : ⌊y/(h/2)⌋ = 2*j+1 := Int.floor_eq_iff.mpr ⟨by
      rw [le_div_iff₀ hp]; push_cast; nlinarith, by
      rw [div_lt_iff₀ hp]; push_cast; nlinarith [hy.2]⟩
    simp [Bands.stripe,row,lower]

theorem coordinate_rectangle (x x' y y' : ℝ) :
    volume.real (Shear.coords ⁻¹' ((Ico x x') ×ˢ (Ico y y'))) =
    max (x'-x) 0 * max (y'-y) 0 := by
  unfold Measure.real
  rw [Shear.coords_preserves.measure_preimage_equiv]
  simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, ENNReal.toReal_ofReal']

theorem stripe_area (h : ℝ) (hh : 0 < h) (i : Fin 2 → ℤ) :
    volume.real (Repair.liftSquare h i ∩ stripeSet h) = h^2/2 ∧
    volume.real (Repair.liftSquare h i \ stripeSet h) = h^2/2 := by
  let x := (i 0 : ℝ)*h
  let y := (i 1 : ℝ)*h
  let I := Ico x (x+h)
  have square (p : Plane) : p ∈ Repair.liftSquare h i ↔ p 0 ∈ I ∧ p 1 ∈ Ico y (y+h) := by
    change (∀ k, p k ∈ Ico ((i k:ℝ)*h) ((i k:ℝ)*h+h)) ↔ _
    exact ⟨fun h => ⟨h 0,h 1⟩, fun h k => by fin_cases k <;> tauto⟩
  have blue : Repair.liftSquare h i ∩ stripeSet h =
      Shear.coords ⁻¹' (I ×ˢ Ico y (y+h/2)) := by
    ext p
    change (p ∈ Repair.liftSquare h i ∧ Bands.stripe (h/2) (p 1)) ↔ p 0 ∈ I ∧ p 1 ∈ Ico y (y+h/2)
    rw [square]
    constructor
    · rintro ⟨⟨hx,hy⟩,hc⟩
      exact ⟨hx,hy.1,(stripe_on_row hh (i 1) hy).mp hc⟩
    · rintro ⟨hx,lo,hi⟩
      have hy : p 1 ∈ Ico y (y+h) := ⟨lo,by linarith⟩
      exact ⟨⟨hx,hy⟩,(stripe_on_row hh (i 1) hy).mpr hi⟩
  have white : Repair.liftSquare h i \ stripeSet h =
      Shear.coords ⁻¹' (I ×ˢ Ico (y+h/2) (y+h)) := by
    ext p
    change (p ∈ Repair.liftSquare h i ∧ ¬Bands.stripe (h/2) (p 1)) ↔ p 0 ∈ I ∧ p 1 ∈ Ico (y+h/2) (y+h)
    rw [square]
    constructor
    · rintro ⟨⟨hx,hy⟩,hc⟩
      exact ⟨hx,le_of_not_gt (fun h => hc ((stripe_on_row hh (i 1) hy).mpr h)),hy.2⟩
    · rintro ⟨hx,lo,hi⟩
      have hy : p 1 ∈ Ico y (y+h) := ⟨by linarith,hi⟩
      exact ⟨⟨hx,hy⟩,fun hc => (not_lt_of_ge lo) ((stripe_on_row hh (i 1) hy).mp hc)⟩
  rw [blue,white]
  unfold I
  rw [coordinate_rectangle,coordinate_rectangle]
  simp only [add_sub_cancel_left,show y+h-(y+h/2) = h/2 by ring,
    max_eq_left hh.le,max_eq_left (by linarith : 0 ≤ h/2)]
  constructor <;> ring

end Superexponential.Smoothing
