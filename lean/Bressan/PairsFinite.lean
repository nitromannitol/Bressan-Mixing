import Bressan.PairsParameters
import Bressan.PairsReversal

/-! Sparse repair of the literal guarded reversal at the explicit dyadic
parameters, including a quantitative tolerance for any smooth approximation. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Repair Bressan.Parameters
open scoped symmDiff

def reversedParameterColor (k : ℕ) : Set Torus :=
  quotientReverse (rawPeriod k) (base_pos k) (topIndex k) '' quotientHalfBand

theorem reversedParameterColor_eq (k : ℕ) :
    reversedParameterColor k = fundamentalColor (parameterColor k) :=
  reversed_halfBand_image _ (base_ge k) (base_even k) _ _ (rawPeriod_calendar k)

theorem parameter_repair (k : ℕ) :
    ∃ (W : List Repair.Stroke) (hw : staysIn W unitRoot.region),
      price W ≤ (2496/Real.log 2)*((stages k:ℝ)/base k)*Real.log (1/Parameters.radius k) ∧
      ∀ (ss : List (ApproxStage (volume : Measure Torus))), ss.map ApproxStage.ideal = quotientWord W hw →
      ∀ D : Set Torus, MeasurableSet D →
        volume ((reversedParameterColor k) ∆ D) + 2*ApproxStage.budget ss ≤
          ENNReal.ofReal ((Parameters.radius k)^2/128) →
        mixed (project ⁻¹' (ApproxStage.actualMap ss '' D)) fraction (Parameters.radius k) := by
  let C := reversedParameterColor k
  have meas : MeasurableSet C := by
    change MeasurableSet (reversedParameterColor k)
    rw [reversedParameterColor_eq]
    exact representative_measurable (parameterColor_measurable k)
  have frac : fractions (wrap ⁻¹' C) (meshDepth k) unitRoot =
      fractions (parameterColor k) (meshDepth k) unitRoot := by
    change fractions (wrap ⁻¹' reversedParameterColor k) _ _ = _
    rw [reversedParameterColor_eq,fundamentalColor_fractions]
  have rsmall := (radius_mem k).2
  have hr := radius_mesh k
  have hn : 2*(1/(2:ℝ)^(meshDepth k)) ≤ 1/2 := by linarith
  obtain ⟨W,hw,hc,terminal⟩ := torus_approximate_sparse_word C meas (meshDepth k) hn
    (by rw [frac]; exact bad_parameterColor_half k)
  refine ⟨W,hw,?_,?_⟩
  · rw [frac] at hc
    refine hc.trans ?_
    calc
      _ ≤ 24*((2/Real.log 2)*Real.log (1/Parameters.radius k))*(52*((stages k:ℝ)/base k)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (meshDepth_log k) (by norm_num))
          (bad_parameterColor k) (bad_nonneg _) (mul_nonneg (by norm_num)
          ((Nat.cast_nonneg _).trans (meshDepth_log k)))
      _ = _ := by ring
  · intro ss eq D hD err
    rw [hr]
    apply terminal ss eq D hD
    have factor : (Parameters.radius k)^2/128=(1/(2:ℝ)^(meshDepth k))^2/32 := by rw [hr]; ring
    rwa [← factor]

end Bressan.Pairs
