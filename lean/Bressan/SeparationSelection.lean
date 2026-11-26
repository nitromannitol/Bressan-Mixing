import Bressan.SpeedFlows

/-! # The selection of the separated points

Section 3, Step 2 of the companion paper. Let `F` be a measure-preserving bijection of the torus,
the inverse of a map `G` that carries `A_1` to within area `η` of the stripes `A_h`, where `1/h` is
a positive integer. Let `Θ` be the vertical translation by an odd multiple `ρ` of `h/2`, which maps
`A_h` onto the complement of `A_h` up to their boundaries. The points `z` of `A_h` with
`0 < x < 1` and `1/3 < y < 2/3` such that the height of `F(z)` lies in `(a, 1/2 - a)` and the height
of `F(Θz)` lies in `(1/2 + a, 1 - a)`, modulo one, form an open set of area at least
`1/6 - h/4 - η - 4a`. Here `F` is given by a continuous lift to the plane. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Separation
open Bressan.Repair Bressan.Chord

/-- The selected set of the companion paper. -/
theorem selection {Φ₁ : Plane → Plane} (hΦ : Continuous Φ₁) (M : Torus ≃ᵐ Torus)
    (hM : MeasurePreserving M volume volume) (proj : ∀ p, project (Φ₁ p) = M.symm (project p))
    {K : ℕ} (hK : 0 < K) {η a ρ : ℝ} (ha : 0 < a)
    (err : volume.real ((M '' quotientHalfBand) ∆ quotientStripes (1/(K:ℝ))) < η)
    (hρ : ∃ j : ℤ, ρ = (2*j+1) * (1/(K:ℝ)) / 2) :
    ∃ S : Set Plane, IsOpen S ∧ S ⊆ {p | 0 < p 0 ∧ p 0 < 1 ∧ 1/3 < p 1 ∧ p 1 < 2/3} ∧
      ENNReal.ofReal (1/6 - 1/(4*K) - η - 4*a) ≤ volume S ∧
      ∀ p ∈ S, Int.fract (Φ₁ p 1) ∈ Ioo a (1/2 - a) ∧
        Int.fract (Φ₁ (p + EuclideanSpace.single 1 ρ) 1) ∈ Ioo (1/2 + a) (1 - a) := by
  sorry

end Bressan.Separation
