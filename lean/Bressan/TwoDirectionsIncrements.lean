import Bressan.TwoDirectionsIncrementsDefs
import Bressan.OneSidedMaximal
import Bressan.LipschitzArea

/-! # The estimate for two increments on the plane -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Bressan.TwoDirections

/-- The sets in (2) are Borel for continuous profiles in each of the four orientations. -/
theorem measurableSet_incrementSet {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (k : ℝ) (uForward vForward : Bool) : MeasurableSet (incrementSet a b k uForward vForward) := by
  sorry

/-- A Lipschitz function whose first partial derivative is nonnegative almost everywhere is
nondecreasing on each horizontal line. -/
theorem monotone_horizontal_of_ae_partialU_nonneg {a : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (ha : LipschitzWith C a) (h : ∀ᵐ p, 0 ≤ partialU a p) (v : ℝ) :
    Monotone fun u => a (u, v) := by
  sorry

/-- The map `(u,v) ↦ (u - K b(u,v),v)` is bi-Lipschitz. Its inverse increases in the
second coordinate along each vertical line, and its preimage does not increase area. -/
theorem exists_increment_homeomorph {b : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (hb : LipschitzWith C b) (hbdd : Bornology.IsBounded (range b))
    (hu : ∀ v, Antitone fun u => b (u, v)) (hv : ∀ u, Monotone fun v => b (u, v))
    {K : ℝ} (hK : 0 < K) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ p, e p = (p.1 - K * b p, p.2)) ∧
      (∃ C₁ : ℝ≥0, LipschitzWith C₁ e) ∧ (∃ C₂ : ℝ≥0, LipschitzWith C₂ e.symm) ∧
      (∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) ∧
      ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s := by
  sorry

/-- Formula (3) for the change of coordinates `w = u - K b(u,v)`. -/
theorem integral_partialV_comp_symm {a b : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ≥0}
    (ha : LipschitzWith C₁ a) (hb : LipschitzWith C₂ b) {K : ℝ} (hK : 0 < K)
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - K * b p, p.2))
    {C₃ : ℝ≥0} (he' : LipschitzWith C₃ e.symm) (hsign : ∀ᵐ p, partialU b p ≤ 0)
    (hT : Integrable (partialV a)) (hJ : Integrable (jacobianDensity a b)) :
    Integrable (partialV (a ∘ e.symm)) ∧
    (∫ p, partialV (a ∘ e.symm) p) = (∫ p, partialV a p) + K * ∫ p, jacobianDensity a b p := by
  sorry

/-- A forward witness in (2), with the two lengths specified. -/
def ForwardWitness (a b : ℝ × ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (ℓ h : ℝ) : Prop :=
  0 < ℓ ∧ 0 < h ∧ h ≤ k * (a (p.1 + ℓ, p.2) - a p) ∧
    ℓ ≤ k * (b (p.1, p.2 + h) - b p)

/-- The first case of (2), where the inverse coordinate reaches the far endpoint, is bounded
by the forward maximal inequality in `v`. -/
theorem volume_increment_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hau : ∀ v, Monotone fun u => a (u, v)) (hav : ∀ u, Monotone fun v => a (u, v))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1)
    (hvol : ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s)
    {C : ℝ≥0} (hcomp : LipschitzWith C (a ∘ e.symm)) (hint : Integrable (partialV (a ∘ e.symm))) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      p.1 + ℓ ≤ (e.symm ((e p).1, p.2 + 2*h)).1} ≤
      ENNReal.ofReal (2 * k * ∫ p, partialV (a ∘ e.symm) p) := by
  sorry

/-- The second case of (2) is bounded by two one-sided maximal estimates, first in `u` and
then in `v`. -/
theorem volume_increment_not_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    {C : ℝ≥0} (hb : LipschitzWith C b) (hbu : ∀ v, Antitone fun u => b (u, v))
    (hbv : ∀ u, Monotone fun v => b (u, v)) (hint : Integrable (fun p => -partialU b p))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      (e.symm ((e p).1, p.2 + 2*h)).1 < p.1 + ℓ} ≤
      ENNReal.ofReal (4 * k * ∫ p, -partialU b p) := by
  sorry

/-- Lemma 1 of *Mixing by turns and shears in two directions*. -/
theorem increments_bound : IncrementsBound := by
  sorry

end Bressan.TwoDirections
