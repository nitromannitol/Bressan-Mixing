import Bressan.SpeedFlows

/-! # Running a flow at a smaller spatial scale

Section 2, Step 3 of the companion paper. For a positive integer `N` the field
`v_N(t,z) = v(t,Nz)/N` has the flow `z ↦ X_t(Nz)/N`, which projects to the flow of `v` under the map
`z ↦ Nz` of the torus. The cost is unchanged, the speed is divided by `N`, and stripes of period `d`
become stripes of period `d/N`. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

/-- The rescaled flow carries `A_{1/N}` to within area `η` of `A_{1/(Nd)}` whenever the original
flow carries `A_1` to within area `η` of `A_{1/d}`. -/
theorem rescale (R : Realized) (N : ℕ) (hN : 0 < N) :
    ∃ S : Realized, cost S.flow = cost R.flow ∧
      (∀ V, SpeedIntegralBound R.flow V → SpeedIntegralBound S.flow (V / N)) ∧
      ∀ d : ℕ, 0 < d →
        volume.real ((S.map '' quotientStripes (1/(N:ℝ))) ∆ quotientStripes (1/((N*d:ℕ):ℝ))) =
          volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/(d:ℝ))) := by
  sorry

end Bressan.Speed
