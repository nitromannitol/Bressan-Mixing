import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The smooth energy cutoff and one-dimensional jump profiles in the construction.
The L¹ derivative estimate is independent of the widths of the transitions.

Adapted from `lean/Bressan/Cutoff.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Real Set
open scoped ContDiff Interval
namespace Superexponential.Smoothing.Cutoff

def ramp (a w t : ℝ) : ℝ := smoothTransition ((t-a)/w)

theorem smooth_ramp (a w : ℝ) : ContDiff ℝ ∞ (ramp a w) := by
  unfold ramp; fun_prop

theorem mono_ramp (a : ℝ) {w : ℝ} (hw : 0 < w) : Monotone (ramp a w) :=
  smoothTransition.monotone.comp fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h a) hw.le

theorem ramp_starts {a w t : ℝ} (hw : 0 < w) (ht : t ≤ a) : ramp a w t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hw.le)

theorem ramp_ends {a w t : ℝ} (hw : 0 < w) (ht : a+w ≤ t) : ramp a w t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hw).2 (by linarith))

def window (a w b v t : ℝ) := ramp a w t - ramp b v t

theorem smooth_window (a w b v : ℝ) : ContDiff ℝ ∞ (window a w b v) :=
  (smooth_ramp a w).sub (smooth_ramp b v)

theorem plateau {a w b v t : ℝ} (hw : 0 < w) (hv : 0 < v) (ht : t ∈ Icc (a+w) b) :
    window a w b v t = 1 := by
  simp [window, ramp_ends hw ht.1, ramp_starts hv ht.2]

theorem outside_window {a w b v t : ℝ} (hw : 0 < w) (hv : 0 < v) (hab : a+w ≤ b)
    (ht : t ≤ a ∨ b+v ≤ t) : window a w b v t = 0 := by
  rcases ht with h|h
  · simp [window, ramp_starts hw h, ramp_starts hv (by linarith : t ≤ b)]
  · simp [window, ramp_ends hw (by linarith : a+w ≤ t), ramp_ends hv h]

theorem window_range {a w b v : ℝ} (hw : 0 < w) (hv : 0 < v) (hab : a+w ≤ b) (t : ℝ) :
    window a w b v t ∈ Icc 0 1 := by
  by_cases ht : t ≤ b
  · rw [window, ramp_starts hv ht, sub_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [window, ramp_ends hw (by linarith : a+w ≤ t)]
    constructor
    · exact sub_nonneg.mpr (smoothTransition.le_one _)
    · exact sub_le_self _ (smoothTransition.nonneg _)

theorem variation {a w b v l r : ℝ} (hw : 0 < w) (hv : 0 < v) (hlr : l ≤ r) :
    (∫ t in l..r, |deriv (window a w b v) t|) ≤ 2 := by
  have smooth (c d : ℝ) : Differentiable ℝ (ramp c d) := (smooth_ramp c d).differentiable (by decide)
  have cont (c d : ℝ) : Continuous (deriv (ramp c d)) := (smooth_ramp c d).continuous_deriv (by decide)
  have db : ∀ t, deriv (window a w b v) t = deriv (ramp a w) t - deriv (ramp b v) t :=
    fun t => deriv_sub ((smooth a w) t) ((smooth b v) t)
  simp_rw [db]
  calc
    _ ≤ ∫ t in l..r, (deriv (ramp a w) t + deriv (ramp b v) t) := by
      apply intervalIntegral.integral_mono_on hlr
        (((cont a w).sub (cont b v)).abs.intervalIntegrable _ _)
        (((cont a w).add (cont b v)).intervalIntegrable _ _)
      intro t _
      change |deriv (ramp a w) t - deriv (ramp b v) t| ≤ deriv (ramp a w) t + deriv (ramp b v) t
      exact abs_le.mpr ⟨by linarith [(mono_ramp a hw).deriv_nonneg (x := t)],
        by linarith [(mono_ramp b hv).deriv_nonneg (x := t)]⟩
    _ = (ramp a w r - ramp a w l) + (ramp b v r - ramp b v l) := by
      rw [intervalIntegral.integral_add ((cont a w).intervalIntegrable _ _) ((cont b v).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (smooth a w) x) ((cont a w).intervalIntegrable _ _),
          intervalIntegral.integral_deriv_eq_sub (fun x _ => (smooth b v) x) ((cont b v).intervalIntegrable _ _)]
    _ ≤ _ := by
      unfold ramp
      linarith [smoothTransition.le_one ((r-a)/w), smoothTransition.le_one ((r-b)/v),
        smoothTransition.nonneg ((l-a)/w), smoothTransition.nonneg ((l-b)/v)]

end Superexponential.Smoothing.Cutoff
