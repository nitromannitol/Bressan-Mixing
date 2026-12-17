import TwoThirds.Sec4_GatherData

/-!
# Dyadic scales of the reserve preparation

The reserve width `g` divides the height of the ordinary half-periods. After exchanging
the rows of height `g`, both columns can be refined from `A_{2g}` to `A_e` in at most
`7 Λ` row refinements.
-/

noncomputable section

namespace TwoThirds

private theorem Sec4_reserve_exp_le {k : ℕ} (hk : 5 ≤ k) :
    Nat.clog 2 (400 * Par.Lambda k) ≤ k + 9 := by
  apply Nat.clog_le_of_le_pow
  have h' : (Par.Lambda k : ℝ) ≤ (2 : ℝ) ^ k := Cost_Lambda_le_m k hk
  have h : Par.Lambda k ≤ 2 ^ k := by exact_mod_cast h'
  rw [pow_add]
  norm_num
  omega

/-- The exponent of the reserve width, with (g = 2^{-\mathrm{exponent}}). -/
def Sec4_reserveExp (k t : ℕ) : ℕ :=
  t + 3 * k + 25 - Nat.clog 2 (400 * Par.Lambda k)

theorem Sec4_g_pow {k t : ℕ} (hk : 5 ≤ k) :
    Par.g k t = 1 / 2 ^ Sec4_reserveExp k t := by
  have h := Sec4_reserve_exp_le hk
  rw [Par.g, Sec4_w_pow, Sec4_half_pow]
  rw [show t + 3 * k + 24 + 1 = Nat.clog 2 (400 * Par.Lambda k) + Sec4_reserveExp k t
    by unfold Sec4_reserveExp; omega, pow_add]
  field_simp

theorem Sec4_g_inv_nat {k t : ℕ} (hk : 5 ≤ k) :
    ((2 ^ Sec4_reserveExp k t : ℕ) : ℝ) * Par.g k t = 1 := by
  rw [Sec4_g_pow hk, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem Sec4_g_divides_H_quarter {k t : ℕ} (hk : 5 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ 2 * (n : ℝ) * Par.g k t = Par.H k t / 2 := by
  have h := Sec4_reserve_exp_le hk
  have hh : t + k + 2 ≤ Sec4_reserveExp k t := by
    unfold Sec4_reserveExp
    omega
  refine ⟨2 ^ (Sec4_reserveExp k t - (t + k + 2)), by positivity, ?_⟩
  rw [Sec4_g_pow hk, Sec4_H_pow, Sec4_half_pow, Nat.cast_pow, Nat.cast_ofNat]
  have he : Sec4_reserveExp k t = (Sec4_reserveExp k t - (t + k + 2)) + (t + k + 2) := by omega
  have hp : (2 : ℝ) ^ Sec4_reserveExp k t =
      2 ^ (Sec4_reserveExp k t - (t + k + 2)) * 2 ^ (t + k + 2) :=
    (congrArg ((2 : ℝ) ^ ·) he).trans (pow_add _ _ _)
  rw [hp]
  field_simp
  rw [show t + k + 2 = (t + k + 1) + 1 by omega, pow_succ]
  ring

theorem Sec4_reserve_refine_exp {k t : ℕ} (hk : 5 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 7 * Par.Lambda k ∧ Par.e k t = 2 * Par.g k t / 2 ^ n := by
  let a := Nat.clog 2 (400 * Par.Lambda k)
  let n := a + 6 * Par.Lambda k
  have hA : a ≤ Par.Lambda k := by
    have h := Sec4_reserve_exp_le hk
    unfold a Par.Lambda at *
    omega
  refine ⟨n, by unfold n Par.Lambda; omega, by unfold n; omega, ?_⟩
  rw [Par.g, Par.e, Sec4_K_Lambda, ← pow_mul]
  have hn : n = a + Par.Lambda k * 6 := by unfold n; omega
  rw [hn, pow_add]
  change Par.w k t / 2 ^ (Par.Lambda k * 6) =
    2 * (2 ^ a * (Par.w k t / 2)) / (2 ^ a * 2 ^ (Par.Lambda k * 6))
  field_simp

end TwoThirds
