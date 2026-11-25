import Bressan.ConsequencesAccuracy

/-! # Superpolynomial density accuracy at sublogarithmic action -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Bressan.Consequences
open Chord

/-- A real accuracy exponent may vary with the observation radius. Its
contribution to the action bound is at most linear. -/
theorem exponent_accuracy :
    ∃ C > (0:ℝ), ∀ ε k : ℝ, 0 < ε → 4 ≤ logScale ε → 0 ≤ k →
      ∃ X : IncompressibleFlow,
        cost X ≤ C*(k+1)*logScale ε/Real.log (logScale ε) ∧
        ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane, deviation X r p ≤ Real.exp (-(k*logScale ε)) := by
  obtain ⟨C,hC,joint⟩ := joint_accuracy
  refine ⟨C,hC,?_⟩
  intro ε k hp hL hk
  let δ := Real.exp (-(k*logScale ε))
  have posL : 0 < logScale ε := by linarith
  have eq : logScale (ε*δ) = (k+1)*logScale ε := by
    change Real.log (1/(ε*Real.exp (-(k*logScale ε)))) = _
    rw [one_div,Real.log_inv,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
    have v : logScale ε = -Real.log ε := by simp [logScale,one_div]
    rw [v]; ring
  have inc : logScale ε ≤ logScale (ε*δ) := by rw [eq]; nlinarith [mul_nonneg hk posL.le]
  have dsmall : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk posL.le))
  obtain ⟨X,px,bounds⟩ := joint ε δ hp (Real.exp_pos _) dsmall (hL.trans inc)
  refine ⟨X,px.trans ?_,bounds⟩
  calc
    _ ≤ C*logScale (ε*δ)/Real.log (logScale ε) :=
      div_le_div_of_nonneg_left (by positivity [posL.trans_le inc]) (Real.log_pos (by linarith))
        (Real.log_le_log posL inc)
    _ = _ := by rw [eq]; ring

/-- There is one family, indexed by every sufficiently small observation
radius. Its cost divided by log(1/ε) tends to zero. Its worst density error
on all centered disks of all radii between ε and 1/2 is smaller than every
fixed positive integer power of ε. -/
theorem superpolynomial_accuracy :
    ∃ X : ℝ → IncompressibleFlow,
      Tendsto (fun ε => cost (X ε)/logScale ε) (𝓝[>] 0) (𝓝 0) ∧
      ∀ m : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane,
        deviation (X ε) r p ≤ ε^m := by
  classical
  obtain ⟨C,hC,per⟩ := exponent_accuracy
  let k (ε : ℝ) := Real.sqrt (Real.log (logScale ε))
  have atK : Tendsto k (𝓝[>] 0) atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp logScale_tendsto)
  have perR (ε : ℝ) (g : goodRadius ε) := per ε (k ε) g.1 g.2.2 (Real.sqrt_nonneg _)
  obtain ⟨fallback,_,_⟩ := counterexample
  let X (ε : ℝ) := if g : goodRadius ε then (perR ε g).choose else fallback 0
  have valid (ε : ℝ) (g : goodRadius ε) :
      cost (X ε) ≤ C*(k ε+1)*logScale ε/Real.log (logScale ε) ∧
      ∀ r ∈ Icc ε (1/2:ℝ), ∀ p : Plane, deviation (X ε) r p ≤ Real.exp (-(k ε*logScale ε)) := by
    simpa only [X,dif_pos g] using (perR ε g).choose_spec
  refine ⟨X,?_,?_⟩
  · have upper : Tendsto (fun ε => 2*C/k ε) (𝓝[>] 0) (𝓝 0) := atK.const_div_atTop _
    apply squeeze_zero' _ _ upper
    · filter_upwards [eventually_good] with ε g
      have hl := g.2.2
      apply div_nonneg _ (by linarith)
      unfold cost
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t _
      exact integral_nonneg (fun p => gradientSize_nonneg _)
    · filter_upwards [eventually_good,atK.eventually_ge_atTop 1] with ε g hk
      have hl := g.2.2
      have posL : 0 < logScale ε := by linarith
      have kp : 0 < k ε := by linarith
      have ksq : (k ε)^2 = Real.log (logScale ε) := Real.sq_sqrt (Real.log_nonneg (by linarith))
      have act := (valid ε g).1
      apply (div_le_iff₀ posL).mpr (act.trans ?_)
      rw [← ksq]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hC.le posL.le) (sub_nonneg.mpr hk)]
  · intro m
    filter_upwards [eventually_good,atK.eventually_ge_atTop (m:ℝ)] with ε g large
    intro r hr p
    apply ((valid ε g).2 r hr p).trans
    have hL := g.2.2
    have e : Real.exp (-logScale ε) = ε := by
      simp [logScale,one_div,Real.exp_log g.1]
    calc
      _ ≤ Real.exp ((m:ℝ)*(-logScale ε)) := Real.exp_monotone (by
        nlinarith [mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ logScale ε by linarith)])
      _ = _ := by rw [Real.exp_nat_mul,e]

end Bressan.Consequences
