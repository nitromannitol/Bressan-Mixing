import TwoThirds.ChargeTrim
import TwoThirds.CostArith

/-! ## One level of the recursion costs a constant times Λ³/m per unit of width -/

noncomputable section
namespace TwoThirds

def ChargeScale (k : ℕ) : ℝ := (Par.Lambda k : ℝ)^3 / Par.m k

theorem ChargeScale.nonneg (k : ℕ) : 0 ≤ ChargeScale k :=
  div_nonneg (by positivity) (Cost_m_pos k).le

theorem ChargeRate.nonneg (k t : ℕ) : 0 ≤ ChargeRate k t := by
  have := Sec4_g_pos k t
  have := Sec4_rho_pos k t
  have := Cost_w_pos k t
  have := Cost_m_pos k
  unfold ChargeRate ChargeNew
  positivity

theorem ChargeRate.le (k t : ℕ) :
    ChargeRate k t ≤ 10000000000 * ChargeScale k * Par.rho k t := by
  have hL := Cost_one_le_Lambda k
  have hw := Cost_w_pos k t
  have hr := Sec4_rho_pos k t
  have hm := Cost_m_pos k
  have hw' : Par.w k t ≤ Par.rho k t / Par.m k := by
    rw [le_div_iff₀ hm, Sec4_rho_Kw, mul_comm]
    exact mul_le_mul_of_nonneg_right (Cost_m_le_K k) hw.le
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)) hw.le
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (show 2 ≤ 3 by decide)) hw.le
  have h₃ := mul_le_mul_of_nonneg_left hw' (pow_nonneg (Nat.cast_nonneg (Par.Lambda k) :
    (0 : ℝ) ≤ Par.Lambda k) 3)
  have h₄ := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := 3))
    (div_nonneg hr.le hm.le)
  have hg := mul_le_mul_of_nonneg_left (Cost_g_le k t) (sq_nonneg (Par.Lambda k : ℝ))
  unfold ChargeRate ChargeNew ChargeScale
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄, hg, mul_nonneg hr.le (inv_nonneg.mpr hm.le)]

theorem ChargeRate.cells {k t : ℕ} {S : Input} (h : IsInput k t S) :
    ChargeRate k t * ChargeCells S ≤ 20000000000 * ChargeScale k * activeWidth k t S := by
  have e := mul_le_mul_of_nonneg_right (ChargeRate.le k t) (ChargeCells_nonneg S)
  have h' := mul_le_mul_of_nonneg_left (ChargeCells_le h) (ChargeScale.nonneg k)
  linarith only [e, h', mul_nonneg (ChargeScale.nonneg k) (Sec4_activeWidth_nonneg h)]

theorem ChargeRetired.nonneg (k t : ℕ) (S : Input) : 0 ≤ ChargeRetired k t S := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.cast_nonneg _

theorem ChargeKept.trim {k t : ℕ} {S : Input} (h : IsInput k t S) :
    ChargeKept k t (Sec4_trimInput k t S) + ChargeUnit k t * ChargeRetired k t S ≤
      ChargePotential k t S + 20000000000 * ChargeScale k * activeWidth k t S := by
  obtain ⟨hc, he⟩ := ChargeDelta.trim k t S
    (fun D hD i hi => ((h.2.1 D hD).2.2.2 i hi).2.1)
  have hr := ChargeRetired.nonneg k t S
  have hm := mul_le_mul_of_nonneg_left (show ChargeCells (Sec4_trimInput k t S) ≤ ChargeCells S
    by linarith only [he, hr]) (ChargeRate.nonneg k t)
  have hk : (k : ℝ) ≤ (Par.Lambda k : ℝ)^2 := by
    have hL := Cost_one_le_Lambda k
    have h1 : (k : ℝ) ≤ Par.Lambda k := by exact_mod_cast (show k ≤ Par.Lambda k by
      unfold Par.Lambda; omega)
    nlinarith
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (Sec4_rho_pos k t).le) hr
  unfold ChargeUnit at hc ⊢
  unfold ChargeKept ChargePotential
  linarith only [hc, hm.trans (ChargeRate.cells h), hg, ChargeGaps.trim h, Sec4_H_pos k t]

end TwoThirds
