import Bressan.Statement

/-! # The velocity of a flow with Jacobian one is divergence-free

For a flow in the sense of `IncompressibleFlow`, Liouville's formula expresses the time derivative
of the Jacobian determinant of `X_t` at `p` as the divergence of the velocity at `X_t(p)` times that
determinant. The determinant equals one for `0 ≤ t ≤ 1`, so the divergence vanishes on the range of
`X_t`, which has full area, and hence everywhere by continuity. -/
noncomputable section
open Set MeasureTheory
namespace Bressan

/-- The velocity of a flow whose Jacobian is one for `0 ≤ t ≤ 1` is divergence-free at those
times. -/
theorem IncompressibleFlow.divergence_free (X : IncompressibleFlow) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (X.velocity t) p = 0 := by
  sorry

end Bressan
