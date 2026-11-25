import Bressan.Statement
import Bressan.Parameters

/-! The last limit in the paper. It is enough to construct the flows at the
explicit dyadic parameters below with a constant uniform in the parameters. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace Bressan.Parameters

def radius (n : ℕ) : ℝ := 1 / (base n : ℝ) ^ (stages n + 1)

theorem log_scale (n : ℕ) :
    Real.log (1 / radius n) = ((stages n : ℝ) + 1) * Real.log (base n) := by
  simp [radius, Real.log_pow]

theorem radius_mem (n : ℕ) : radius n ∈ Ioo 0 (1 / 4 : ℝ) := by
  obtain ⟨hj,hb⟩ := admissible n
  have hb' : (64:ℝ) ≤ base n := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ (base n : ℝ)^stages n := one_le_pow₀ (by linarith)
  have hpos : (0:ℝ) < base n := by linarith
  constructor
  · unfold radius; positivity
  · unfold radius
    rw [one_div_lt_one_div (pow_pos hpos _) (by norm_num), pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ base n by positivity)]

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => 1 / (u n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    convert h.const_mul (1/1024:ℝ) using 1
    · funext n; simp [u, pow_add]
    · simp
  apply squeeze_zero (fun n => (radius_mem n).1.le) _ hu
  intro n
  obtain ⟨hj,hb⟩ := admissible n
  have hJ : (1:ℝ) ≤ stages n := by exact_mod_cast (show 1 ≤ stages n by omega)
  have hB : (1:ℝ) ≤ base n := by exact_mod_cast (show 1 ≤ base n by omega)
  have h1 : (1:ℝ) ≤ (base n : ℝ)^stages n := one_le_pow₀ hB
  have hU : (0:ℝ) < u n := by unfold u; positivity
  apply one_div_le_one_div_of_le hU
  change (u n : ℝ) ≤ (base n : ℝ)^(stages n+1)
  rw [pow_succ]
  calc (u n : ℝ) ≤ (stages n : ℝ) * u n := by nlinarith
       _ = base n := by simp [base]
       _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0:ℝ) ≤ base n)]

/-- All work in this hypothesis is at finite scales. Smoothness, mixing of the
actual half-band, and the uniform action estimate refer to the same flow. -/
def FiniteConstruction : Prop :=
  ∃ C > (0:ℝ), ∀ n : ℕ, ∃ X : IncompressibleFlow,
    mixed (finalColor X) fraction (radius n) ∧
    cost X ≤ C * ((base n : ℝ) + stages n) +
      C * ((stages n : ℝ) / base n) * Real.log (1 / radius n)

theorem counterexample_of_finite_construction (h : FiniteConstruction) : Counterexample := by
  obtain ⟨C,hC,h⟩ := h
  choose X hm hc using h
  refine ⟨X, radius, radius_mem, radius_tendsto, hm, ?_⟩
  have ht := majorant_vanishes.const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · have hpos := (radius_mem n).1
    have hsmall := (radius_mem n).2
    have hl : 0 < Real.log (1 / radius n) := Real.log_pos (by rw [lt_div_iff₀ hpos]; linarith)
    apply div_nonneg _ hl.le
    unfold cost
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    exact integral_nonneg (fun _ => gradientSize_nonneg _)
  · have hpos := (radius_mem n).1
    have hsmall := (radius_mem n).2
    have hl : 0 < Real.log (1 / radius n) := Real.log_pos (by rw [lt_div_iff₀ hpos]; linarith)
    calc
      _ ≤ _ := div_le_div_of_nonneg_right (hc n) hl.le
      _ = C * (((base n : ℝ) + stages n) / (((stages n : ℝ)+1) * Real.log (base n)) +
            (stages n : ℝ) / base n) := by
        rw [← log_scale]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_estimate n) hC.le

end Bressan.Parameters
