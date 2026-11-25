import Bressan.ChordCorollary

/-! # The original conjecture consequence of the all-radius band construction -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Bressan.Chord

private theorem fraction_le_quarter : fraction ≤ 1/4 := by
  unfold fraction
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.pi_gt_three]

/-- Specialize the same all-radius family to an explicit sequence.  The
action divided by the logarithm tends to zero and every flow starts from
the prescribed strict half-band in the original statement. -/
theorem counterexample_of_allRadius (allR : AllRadiusBandCorollary) : Counterexample := by
  obtain ⟨C,hC,X,atR,_⟩ := allR
  let L (n : ℕ) : ℝ := n+4
  let r (n : ℕ) : ℝ := Real.exp (-(L n))
  have logR (n : ℕ) : logScale (r n) = L n := by simp [logScale,r,one_div]
  have hL (n : ℕ) : 4 ≤ L n := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have good (n : ℕ) : goodRadius (r n) := by
    refine ⟨Real.exp_pos _,?_,(logR n).symm ▸ hL n⟩
    have expbd := Real.add_one_le_exp (L n)
    rw [show r n = 1/Real.exp (L n) by simp [r,Real.exp_neg,one_div]]
    exact (one_div_lt_one_div (Real.exp_pos _) (by norm_num)).mpr (by linarith [hL n])
  have Ltop : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have rzero : Tendsto r atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Ltop)
  refine ⟨fun n => X (r n), r,fun n => ⟨(good n).1,(good n).2.1⟩,rzero,?_,?_⟩
  · intro n p
    obtain ⟨lo,hi⟩ := (atR _ (good n)).2.1 p
    have k := mul_le_mul_of_nonneg_right fraction_le_quarter
      (measureReal_nonneg (μ := volume) (s := Metric.ball p (r n)))
    exact ⟨k.trans lo,k.trans hi⟩
  · have bd : Tendsto (fun n => C / Real.log (L n)) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp Ltop).const_div_atTop _
    apply squeeze_zero _ _ bd
    · intro n
      have pos : 0 < logScale (r n) := by rw [logR]; linarith [hL n]
      apply div_nonneg _ pos.le
      unfold cost
      apply intervalIntegral.integral_nonneg (by norm_num)
      exact fun t _ => integral_nonneg (fun q => gradientSize_nonneg _)
    · intro n
      have hc := (atR _ (good n)).1
      rw [logR] at hc
      change cost (X (r n)) / logScale (r n) ≤ _
      rw [logR,div_le_iff₀ (show 0 < L n by linarith [hL n])]
      exact hc.trans_eq (by ring)

/-- The only mathematical premise is the finite parallel-band theorem.
All choices of radii, disk estimates, and limiting steps are discharged. -/
theorem counterexample_of_finiteBand (h : FiniteBandConstruction) : Counterexample :=
  counterexample_of_allRadius (allRadius_of_finite h)

theorem no_log_lower_bound_of_finiteBand (h : FiniteBandConstruction) : ¬ LogLowerBound :=
  counterexample_refutes_bound (counterexample_of_finiteBand h)

end Bressan.Chord
