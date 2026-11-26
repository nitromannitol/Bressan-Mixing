import Bressan.Counterexample
import Bressan.FlowDivergence
import Bressan.TorusArea

/-! # Theorem 1 of the paper on Conjecture 1 in the form of `Bressan.BandTheorem`

The library proves Theorem 1 as `Bressan.finite_band_construction`, with an area error at most `η`
and the blue set at time one described as the lift of a measurable set of the torus. This file
derives the statement `Bressan.BandTheorem`, which uses only Mathlib: the blue set is the image of
`A_1 = {0 ≤ y mod 1 < 1/2}` under the time-one map, the error is less than `η`, and the velocity is
divergence-free. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan

theorem band_theorem : BandTheorem := by
  obtain ⟨C, hC, H⟩ := finite_band_construction
  refine ⟨C, hC, fun B J hB mB hJ η hη => ?_⟩
  obtain ⟨X, A, hA, hX, err, price⟩ := H B J hB mB hJ (η/2) (by positivity)
  refine ⟨X, X.divergence_free, ?_, price⟩
  have hM : 0 < B ^ J := pow_pos (by omega) J
  rw [(TorusArea.cell_error hM X A hA hX).2, symmDiff_comm]
  linarith

end Bressan
