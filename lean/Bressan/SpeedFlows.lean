import Bressan.Action
import Bressan.FlowList
import Bressan.ChordMixing
import Bressan.RepairFlowColor

/-! # Flows with a known time-one map on the torus, and their speed

A `Realized` flow is an area-preserving flow on the torus together with the measure-preserving
bijection of the torus that its time-one map induces. The companion paper measures the speed of a
velocity field `v` by `𝒱(v) = ∫₀¹ sup_z |v(t,z)| dt`. Here the speed is bounded by a smooth
nonnegative function `σ` of time, `|v(t,z)| ≤ σ(t)` for `0 ≤ t ≤ 1`, and `𝒱(v)` is bounded by the
integral of `σ`. Concatenation adds both the costs and these integrals. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff symmDiff
namespace Bressan

theorem cost_nonneg (X : IncompressibleFlow) : 0 ≤ cost X :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => integral_nonneg (fun _ => gradientSize_nonneg _))

end Bressan

namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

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
  sorry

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

end Bressan.Speed
