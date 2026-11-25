import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! An explicit dyadic subsequence of admissible parameters in the construction.
The ratio B/J grows like u while log B grows at least like u². -/
noncomputable section
open Filter
open scoped Topology

namespace Bressan.Parameters

def u (n : ℕ) : ℕ := 2 ^ (n + 10)
def stages (n : ℕ) : ℕ := 2 ^ (u n ^ 2)
def base (n : ℕ) : ℕ := stages n * u n

theorem base_dyadic (n : ℕ) : base n = 2 ^ (u n ^ 2 + (n+10)) := by
  simp [base, stages, u, pow_add]

theorem admissible (n : ℕ) : 2 ≤ stages n ∧ 64 ≤ base n := by
  have hu : 4 ≤ u n := by
    unfold u
    calc 4 = 2 ^ 2 := by norm_num
         _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 16 ≤ stages n := by
    unfold stages
    calc 16 = 2 ^ 4 := by decide
         _ ≤ 2 ^ (u n ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact ⟨by omega, le_trans (by decide : 64 ≤ 16 * 4) (Nat.mul_le_mul hJ hu)⟩

theorem ratio_estimate (n : ℕ) :
    ((base n : ℝ) + stages n) / (((stages n : ℝ) + 1) * Real.log (base n)) +
      (stages n : ℝ) / base n ≤ (2 / Real.log 2 + 1) / u n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : 0 < (stages n : ℝ) := by obtain ⟨h, _⟩ := admissible n; positivity
  have hu : (1:ℝ) ≤ u n := by exact_mod_cast (show 1 ≤ u n by unfold u; exact Nat.one_le_pow _ _ (by decide))
  have hu0 : 0 < (u n : ℝ) := by linarith
  have hb : (base n : ℝ) = (stages n : ℝ) * u n := by simp [base]
  have hlog : (u n : ℝ)^2 * Real.log 2 ≤ Real.log (base n) := by
    rw [base_dyadic, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) h2.le]
  have hlogpos : 0 < Real.log (base n) :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hu0) h2) hlog
  have hsum : (base n : ℝ) + stages n ≤ 2 * stages n * u n := by
    rw [hb]
    nlinarith [mul_nonneg hj.le (sub_nonneg.mpr hu)]
  have hfrac : ((base n : ℝ) + stages n) /
      (((stages n : ℝ)+1) * Real.log (base n)) ≤ 2 / (u n * Real.log 2) := by
    rw [div_le_div_iff₀ (mul_pos (by positivity) hlogpos) (mul_pos hu0 h2)]
    calc
      _ ≤ (2 * stages n * u n) * (u n * Real.log 2) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (2 * stages n) * ((u n : ℝ)^2 * Real.log 2) := by ring
      _ ≤ (2 * stages n) * Real.log (base n) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by nlinarith
  have hq : (stages n : ℝ) / base n = 1 / (u n : ℝ) := by
    rw [hb]
    field_simp
  rw [hq]
  calc
    _ ≤ 2 / (u n * Real.log 2) + 1 / u n := add_le_add hfrac le_rfl
    _ = _ := by ring

theorem majorant_vanishes :
    Tendsto (fun n : ℕ => (2 / Real.log 2 + 1) / (u n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have ht := h.const_mul ((2 / Real.log 2 + 1) / 1024)
  convert ht using 1
  · funext n
    simp [u, pow_add]
    ring
  · simp

end Bressan.Parameters
