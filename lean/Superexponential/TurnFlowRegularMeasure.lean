import Superexponential.TurnFlowRegularEdge

/-!
# Linear maps of the plane of determinant `±1` do not increase Lebesgue measure of preimages

A map `L` *compresses nothing* (`Preserves`) if `volume (L ⁻¹' B) ≤ volume B` for every set `B`.
This is closed under composition, holds for the quarter turn and its iterates, and for the linear
maps `x ↦ (p x₁ + q x₂, r x₁ + s x₂)` with `|p s - q r| = 1`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnFlowRegular

/-- The preimages of every set under `L` have no larger Lebesgue measure than the set. -/
def Preserves (L : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ B : Set (ℝ × ℝ), volume (L ⁻¹' B) ≤ volume B

theorem Preserves.comp {L M : ℝ × ℝ → ℝ × ℝ} (hL : Preserves L) (hM : Preserves M) :
    Preserves (L ∘ M) := fun B => by
  rw [Set.preimage_comp]
  exact (hM _).trans (hL B)

theorem preserves_id : Preserves id := fun _ => le_rfl

theorem Preserves.iterate {L : ℝ × ℝ → ℝ × ℝ} (hL : Preserves L) (n : ℕ) : Preserves (L^[n]) := by
  induction n with
  | zero => exact preserves_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hL

/-- A linear map of the plane of determinant of absolute value one preserves Lebesgue measure of
preimages. -/
theorem preserves_linear (p q r s : ℝ) (h : |p * s - q * r| = 1) :
    Preserves (fun x : ℝ × ℝ => (p * x.1 + q * x.2, r * x.1 + s * x.2)) := fun B => by
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![p, q; r, s]
  have hdet : LinearMap.det f = p * s - q * r := by
    rw [LinearMap.det_toLin]; simp [Matrix.det_fin_two]
  have hf : ∀ x, f x = (p * x.1 + q * x.2, r * x.1 + s * x.2) := Matrix.toLin_finTwoProd_apply _ _ _ _
  have e : (fun x : ℝ × ℝ => (p * x.1 + q * x.2, r * x.1 + s * x.2)) = f := funext fun x => (hf x).symm
  rw [e]
  have hne : LinearMap.det f ≠ 0 := by
    rw [hdet]; intro h0; rw [h0] at h; simp at h
  rw [Measure.addHaar_preimage_linearMap volume hne, hdet, abs_inv, h]
  simp

theorem preserves_rot : Preserves rot := by
  have := preserves_linear 0 (-1) 1 0 (by norm_num)
  convert this using 2 with x
  ext <;> simp [rot]

end Superexponential.TurnFlowRegular
