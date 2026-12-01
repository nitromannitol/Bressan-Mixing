import Superexponential.Smoothing.RoundedSquare
import Superexponential.Smoothing.Cutoff

/-! Choose the smooth cutoff on the energy levels and give a uniform numerical
bound for the integrated gradient of the resulting compactly supported field.

Adapted from `lean/Bressan/EnergyCutoff.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Interval
namespace Superexponential.Smoothing.Smooth

def energyProfile {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/2) : Profile where
  g := Cutoff.window (α/2) (α/2) β ((1/2-β)/2)
  a := α/2
  b := β + (1/2-β)/2
  smooth := Cutoff.smooth_window _ _ _ _
  a_pos := by linarith
  b_lt := by linarith
  nonneg E := (Cutoff.window_range (by linarith : 0 < α/2) (by linarith : 0 < (1/2-β)/2)
    (by linarith : α/2+α/2 ≤ β) E).1
  eq_zero_of_le E h := Cutoff.outside_window (by linarith) (by linarith) (by linarith) (Or.inl h)
  eq_zero_of_ge E h := Cutoff.outside_window (by linarith) (by linarith) (by linarith) (Or.inr h)

theorem profile_plateau {α β E : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/2)
    (h : E ∈ Icc α β) : (energyProfile hα hαβ hβ).g E = 1 := by
  exact Cutoff.plateau (by linarith) (by linarith) ⟨by linarith [h.1],h.2⟩

theorem profile_variation {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/2) :
    (∫ E, |deriv (energyProfile hα hαβ hβ).g E|) ≤ 2 := by
  let P := energyProfile hα hαβ hβ
  have hg {E : ℝ} (h : E ∉ Ioc (0:ℝ) 1) : |deriv P.g E| = 0 := by
    by_cases u : E ≤ 0
    · rw [P.deriv_eq_zero_of_lt (lt_of_le_of_lt u P.a_pos),abs_zero]
    · have := P.b_lt
      have he : 1 < E := lt_of_not_ge (fun e => h ⟨lt_of_not_ge u,e⟩)
      rw [P.deriv_eq_zero_of_gt (by linarith),abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun E h => hg h),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact Cutoff.variation (by linarith) (by linarith) (by norm_num)

theorem uniform_rotation_gradient {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/2)
    {p : ℕ} (hp : 0 < p) : let P := energyProfile hα hαβ hβ
    (∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))) ≤ 64 := by
  apply (lintegral_entrySum_fderiv_rotField_le hp _).trans
  have := profile_variation hα hαβ hβ
  exact (ENNReal.ofReal_le_ofReal (by linarith : 32 * (∫ E, |deriv (energyProfile hα hαβ hβ).g E|) ≤ 64)).trans (by norm_num)

end Superexponential.Smoothing.Smooth
