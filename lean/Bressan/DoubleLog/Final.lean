import Bressan.DoubleLog.Theorem
import Bressan.DoubleLog.Corollary
import Bressan.DoubleLog.Mixing
import Bressan.DoubleLog.UniformCost
import Bressan.DoubleLog.Band
import Bressan.DoubleLog.Smoothing
import Bressan.DoubleLog.Frozen
import Bressan.DoubleLog.EnergyGrowth
import Bressan.DoubleLog.Decomp
import Bressan.DoubleLog.ShearSplitProof
import Bressan.DoubleLog.Glue7

/-! # Theorem 1 and Corollary 2 of *A double logarithmic lower bound for the cost of mixing*

This file proves `DoubleLogBound` (Theorem 1) and `ScaleBound` (Corollary 2), stated in
`Bressan/DoubleLogStatement.lean`, by putting the proofs of the other files together:

* Theorem 1 follows from Lemma 4 (`mixing_lemma`), Proposition 3 and the uniform bound on the cost
  (`uniform_cost`), by `doubleLogBound_of`.
* Proposition 3 follows from the four steps of Section 6 (`bandEstimate_of`): Step 1
  (`smoothing_step`), Step 2 at one time (`frozenFieldStep_of`, from Proposition 8), and Step 3
  (`frozen_flow`, `energy_growth`).
* Proposition 8 is `localDecomposition_of`, with Step 4 of its proof `shear_split`.
* Corollary 2 follows from Theorem 1 by a change of time (`scaleBound_of`).
-/

namespace Bressan.DoubleLog

/-- Proposition 3 of the paper. -/
theorem band_estimate : BandEstimate :=
  bandEstimate_of smoothing_step (frozenFieldStep_of (localDecomposition_of shear_split))
    frozen_flow energy_growth

/-- Theorem 1 of the paper. If `0 < ε < 1/16` and a smooth area-preserving flow makes the lower
half `1/4`-mixed at scale `ε` at time one, then its cost is at least
`log log (1/ε) / (2.6·10¹⁰) - 1` and at least `10⁻¹⁵ log log (1/ε)`. -/
theorem doubleLogBound : DoubleLogBound :=
  doubleLogBound_of mixing_lemma band_estimate uniform_cost

/-- Corollary 2 of the paper: a flow on `[0, τ]` whose gradient has `L¹` norm at most `C` at every
time is mixed at no scale below `exp (-exp (2.6·10¹⁰ (C τ + 1)))`. -/
theorem scaleBound : ScaleBound :=
  scaleBound_of doubleLogBound

end Bressan.DoubleLog
