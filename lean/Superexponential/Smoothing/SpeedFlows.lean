import Superexponential.Smoothing.Action
import Superexponential.Smoothing.FlowList
import Superexponential.Smoothing.ChordMixing
import Superexponential.Smoothing.RepairFlowColor

/-! # Flows with a known time-one map on the torus, and their speed

A `Realized` flow is an area-preserving flow on the torus together with the measure-preserving
bijection of the torus that its time-one map induces. The paper on Conjecture 2 measures the speed
of a velocity field `v` by `𝒱(v) = ∫₀¹ sup_z |v(t,z)| dt`. Here the speed is bounded by a smooth
nonnegative function `σ` of time, `|v(t,z)| ≤ σ(t)` for `0 ≤ t ≤ 1`, and `𝒱(v)` is bounded by the
integral of `σ`. Concatenation adds both the costs and these integrals.

Adapted from `lean/Bressan/SpeedFlows.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff symmDiff
namespace Superexponential.Smoothing

theorem cost_nonneg (X : IncompressibleFlow) : 0 ≤ cost X :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => integral_nonneg (fun _ => gradientSize_nonneg _))

end Superexponential.Smoothing

namespace Superexponential.Smoothing.Speed
open Superexponential.Smoothing.Repair Superexponential.Smoothing.Chord

/-- An area-preserving flow whose time-one map projects to a measure-preserving bijection of the
torus. -/
structure Realized where
  flow : IncompressibleFlow
  map : Torus ≃ᵐ Torus
  preserving : MeasurePreserving map volume volume
  projects : ∀ p, project (flow.trajectory 1 p) = map (project p)

/-- The speed of `X` at time `t` is at most `σ t` for `0 ≤ t ≤ 1`. -/
def SpeedBound (X : IncompressibleFlow) (σ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖X.velocity t p‖ ≤ σ t

/-- The speed of `X` is bounded by a smooth nonnegative function of time whose integral over
`[0,1]` is at most `V`. -/
def SpeedIntegralBound (X : IncompressibleFlow) (V : ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 ≤ σ t) ∧ SpeedBound X σ ∧ ∫ t in (0:ℝ)..1, σ t ≤ V

/-- Running two flows one after the other adds the integrals of their speeds. -/
theorem speed_append {X Y : IncompressibleFlow} {V W : ℝ} (hX : SpeedIntegralBound X V)
    (hY : SpeedIntegralBound Y W) : SpeedIntegralBound (Concatenation.append X Y) (V + W) := by
  obtain ⟨σ, sσ, nσ, bσ, iσ⟩ := hX
  obtain ⟨τ, sτ, nτ, bτ, iτ⟩ := hY
  let f := Concatenation.first
  let g := Concatenation.second
  have fs : ContDiff ℝ ∞ f := Concatenation.first_smooth
  have gs : ContDiff ℝ ∞ g := Concatenation.second_smooth
  have fmono : Monotone f := Real.smoothTransition.monotone.comp (fun x y h => by linarith)
  have gmono : Monotone g := Real.smoothTransition.monotone.comp (fun x y h => by linarith)
  have dsmooth (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (deriv k) :=
    ContDiff.deriv' (n := ∞) (by simpa using hk)
  have changeTime (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (h : ℝ → ℝ) (hh : Continuous h) :
      (∫ t in (0:ℝ)..1, deriv k t * h (k t)) = ∫ s in k 0..k 1, h s := by
    simpa only [mul_comm,Function.comp_apply] using intervalIntegral.integral_comp_mul_deriv
      (a := (0:ℝ)) (b := 1) (g := h) (fun t _ => (hk.differentiable (by decide) t).hasDerivAt)
      (hk.continuous_deriv (by decide)).continuousOn hh
  have ii (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (h : ℝ → ℝ) (hh : Continuous h) :
      IntervalIntegrable (fun t => deriv k t * h (k t)) volume 0 1 :=
    ((hk.continuous_deriv (by decide)).mul (hh.comp hk.continuous)).intervalIntegrable _ _
  refine ⟨fun t => deriv f t * σ (f t) + deriv g t * τ (g t), ?_, ?_, ?_, ?_⟩
  · exact ((dsmooth f fs).mul (sσ.comp fs)).add ((dsmooth g gs).mul (sτ.comp gs))
  · intro t
    exact add_nonneg (mul_nonneg fmono.deriv_nonneg (nσ _)) (mul_nonneg gmono.deriv_nonneg (nτ _))
  · intro t _ p
    change ‖deriv f t • X.velocity (f t) p + deriv g t • Y.velocity (g t) p‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg fmono.deriv_nonneg]
      exact mul_le_mul_of_nonneg_left (bσ _ (Concatenation.first_range t) p) fmono.deriv_nonneg
    · rw [norm_smul, Real.norm_of_nonneg gmono.deriv_nonneg]
      exact mul_le_mul_of_nonneg_left (bτ _ (Concatenation.second_range t) p) gmono.deriv_nonneg
  · have f0 : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have f1 : f 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have g0 : g 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have g1 : g 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [intervalIntegral.integral_add (ii f fs σ sσ.continuous) (ii g gs τ sτ.continuous),
      changeTime f fs σ sσ.continuous, changeTime g gs τ sτ.continuous, f0, f1, g0, g1]
    linarith

/-- The concatenation of two realized flows realizes the composition of their maps. -/
def Realized.append (R S : Realized) : Realized where
  flow := Concatenation.append R.flow S.flow
  map := R.map.trans S.map
  preserving := S.preserving.comp R.preserving
  projects := by
    intro p
    change project (Concatenation.motion R.flow S.flow 1 p) = _
    rw [Concatenation.endpoint_motion, S.projects, R.projects]
    rfl

theorem Realized.cost_append (R S : Realized) :
    cost (R.append S).flow = cost R.flow + cost S.flow :=
  Concatenation.cost_append R.flow S.flow

/-- Errors in area add under composition with a measure-preserving bijection of the torus. -/
theorem transport_error (M₁ M₂ : Torus ≃ᵐ Torus) (h₂ : MeasurePreserving M₂ volume volume)
    (A B C : Set Torus) :
    volume.real ((M₂ '' (M₁ '' A)) ∆ C) ≤
      volume.real ((M₁ '' A) ∆ B) + volume.real ((M₂ '' B) ∆ C) := by
  set S := M₁ '' A
  have hmeas : volume.real ((M₂ '' S) ∆ (M₂ '' B)) = volume.real (S ∆ B) := by
    rw [← Set.image_symmDiff M₂.injective, M₂.image_eq_preimage_symm]
    exact congrArg ENNReal.toReal ((h₂.symm M₂).measure_preimage_equiv _)
  calc volume.real ((M₂ '' S) ∆ C)
      ≤ volume.real (((M₂ '' S) ∆ (M₂ '' B)) ∪ ((M₂ '' B) ∆ C)) :=
        measureReal_mono (symmDiff_triangle _ _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ = _ := by rw [hmeas]

end Superexponential.Smoothing.Speed
