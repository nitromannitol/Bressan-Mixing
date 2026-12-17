import TwoThirds.Statements

/-!
# Section 4, file 1: the arithmetic of the parameters (tex 216-224)

All the parameters are powers of two (tex 224):
`H_t = 2^{-(t+k)}`, `ρ_t = 2^{-(t+2k)}`, `w_t = 2^{-(t+3k+24)}`, `e_t = 2^{-(t+9k+168)}`,
`τ = 2^{-(J+33k+744)}`, `K = 2^{k+24} = 2^Λ`, `V = 2^{2k+24}`. Divisibilities are then comparisons of
exponents (`Sec4_Mul_pow2`). `Sec4_Mul a b` says that `b` is an integer multiple of `a`.

`step_1_arithmetic` is not proved here: it is `step_1_arithmetic_holds` in `TwoThirds/Tree.lean`.
-/

noncomputable section

namespace TwoThirds

/-! ### Positivity -/

theorem Sec4_m_pos (k : ℕ) : 0 < Par.m k := by unfold Par.m; positivity
theorem Sec4_K_pos (k : ℕ) : 0 < Par.K k := by unfold Par.K Par.m; positivity
theorem Sec4_V_pos (k : ℕ) : 0 < Par.V k := by unfold Par.V Par.K Par.m; positivity
theorem Sec4_H_pos (k t : ℕ) : 0 < Par.H k t := by unfold Par.H Par.m; positivity
theorem Sec4_rho_pos (k t : ℕ) : 0 < Par.rho k t := by unfold Par.rho Par.H Par.m; positivity
theorem Sec4_w_pos (k t : ℕ) : 0 < Par.w k t := by
  unfold Par.w Par.rho Par.H Par.K Par.m; positivity
theorem Sec4_e_pos (k t : ℕ) : 0 < Par.e k t := by
  unfold Par.e Par.w Par.rho Par.H Par.K Par.m; positivity
theorem Sec4_tau_pos (k J : ℕ) : 0 < Par.tau k J := by
  unfold Par.tau Par.w Par.rho Par.H Par.K Par.m; positivity
theorem Sec4_g_pos (k t : ℕ) : 0 < Par.g k t := by
  unfold Par.g Par.w Par.rho Par.H Par.K Par.m; positivity

/-! ### Powers of two -/

theorem Sec4_K_pow (k : ℕ) : Par.K k = 2 ^ (k + 24) := by
  rw [Par.K, Par.m, ← pow_add, add_comm]

theorem Sec4_K_Lambda (k : ℕ) : Par.K k = 2 ^ Par.Lambda k := by
  rw [Sec4_K_pow, Par.Lambda, add_comm]

theorem Sec4_V_pow (k : ℕ) : Par.V k = 2 ^ (2 * k + 24) := by
  rw [Par.V, Par.m, Sec4_K_pow, ← pow_add]
  congr 1
  omega

theorem Sec4_H_pow (k t : ℕ) : Par.H k t = 1 / 2 ^ (t + k) := by
  rw [Par.H, Par.m, one_div_pow, div_div, ← pow_add]

theorem Sec4_rho_pow (k t : ℕ) : Par.rho k t = 1 / 2 ^ (t + 2 * k) := by
  rw [Par.rho, Sec4_H_pow, Par.m, div_div, ← pow_add]
  congr 2
  omega

theorem Sec4_w_pow (k t : ℕ) : Par.w k t = 1 / 2 ^ (t + 3 * k + 24) := by
  rw [Par.w, Sec4_rho_pow, Sec4_K_pow, div_div, ← pow_add]
  congr 2
  omega

theorem Sec4_e_pow (k t : ℕ) : Par.e k t = 1 / 2 ^ (t + 9 * k + 168) := by
  rw [Par.e, Sec4_w_pow, Sec4_K_pow, ← pow_mul, div_div, ← pow_add]
  congr 2
  omega

theorem Sec4_tau_pow (k J : ℕ) : Par.tau k J = 1 / 2 ^ (J + 33 * k + 744) := by
  rw [Par.tau, Sec4_w_pow, Sec4_K_pow, ← pow_mul, div_div, ← pow_add]
  congr 2
  simp only [Par.Q, Par.Lambda]
  omega

theorem Sec4_Q_eq (k : ℕ) : Par.Q k = 20 * k + 480 := by
  simp only [Par.Q, Par.Lambda]
  omega

/-- `1 / 2^N` halved. -/
theorem Sec4_half_pow (N : ℕ) : (1 / 2 ^ N : ℝ) / 2 = 1 / 2 ^ (N + 1) := by
  rw [div_div, pow_succ]

/-- `2 · 2^{-(N+1)} = 2^{-N}`. -/
theorem Sec4_two_mul_pow (N : ℕ) : 2 * (1 / 2 ^ (N + 1) : ℝ) = 1 / 2 ^ N := by
  rw [pow_succ]
  field_simp

/-! ### Relations -/

theorem Sec4_H_succ (k t : ℕ) : Par.H k (t + 1) = Par.H k t / 2 := by
  rw [Sec4_H_pow, Sec4_H_pow, Sec4_half_pow]
  congr 2
  omega

theorem Sec4_rho_succ (k t : ℕ) : Par.rho k (t + 1) = Par.rho k t / 2 := by
  rw [Sec4_rho_pow, Sec4_rho_pow, Sec4_half_pow]
  congr 2
  omega

theorem Sec4_w_succ (k t : ℕ) : Par.w k (t + 1) = Par.w k t / 2 := by
  rw [Sec4_w_pow, Sec4_w_pow, Sec4_half_pow]
  congr 2
  omega

/-- `V w_t = H_t` (tex 224). -/
theorem Sec4_Vw (k t : ℕ) : Par.V k * Par.w k t = Par.H k t := by
  rw [Sec4_V_pow, Sec4_w_pow, Sec4_H_pow,
    show t + 3 * k + 24 = (t + k) + (2 * k + 24) by omega, pow_add]
  field_simp
  simp only [pow_add]
  ring

/-- `ρ_t = K w_t`. -/
theorem Sec4_rho_Kw (k t : ℕ) : Par.rho k t = Par.K k * Par.w k t := by
  rw [Sec4_K_pow, Sec4_w_pow, Sec4_rho_pow,
    show t + 3 * k + 24 = (t + 2 * k) + (k + 24) by omega, pow_add]
  field_simp
  simp only [pow_add]

/-- `H_t = m ρ_t`. -/
theorem Sec4_H_mrho (k t : ℕ) : Par.H k t = Par.m k * Par.rho k t := by
  rw [Par.rho]
  field_simp [(Sec4_m_pos k).ne']

/-! ### Integer multiples -/

/-- `b` is an integer multiple of `a`. -/
def Sec4_Mul (a b : ℝ) : Prop := ∃ n : ℤ, b = n * a

theorem Sec4_Mul.refl (a : ℝ) : Sec4_Mul a a := ⟨1, by simp⟩

theorem Sec4_Mul.zero (a : ℝ) : Sec4_Mul a 0 := ⟨0, by simp⟩

theorem Sec4_Mul.add {a b c : ℝ} (hb : Sec4_Mul a b) (hc : Sec4_Mul a c) : Sec4_Mul a (b + c) := by
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨n', rfl⟩ := hc
  exact ⟨n + n', by push_cast; ring⟩

theorem Sec4_Mul.sub {a b c : ℝ} (hb : Sec4_Mul a b) (hc : Sec4_Mul a c) : Sec4_Mul a (b - c) := by
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨n', rfl⟩ := hc
  exact ⟨n - n', by push_cast; ring⟩

theorem Sec4_Mul.zmul {a b : ℝ} (hb : Sec4_Mul a b) (z : ℤ) : Sec4_Mul a (z * b) := by
  obtain ⟨n, rfl⟩ := hb
  exact ⟨z * n, by push_cast; ring⟩

theorem Sec4_Mul.trans {a b c : ℝ} (hab : Sec4_Mul a b) (hbc : Sec4_Mul b c) : Sec4_Mul a c := by
  obtain ⟨n, rfl⟩ := hab
  obtain ⟨n', rfl⟩ := hbc
  exact ⟨n' * n, by push_cast; ring⟩

/-- `2^{-M}` is an integer multiple of `2^{-N}` when `M ≤ N`. -/
theorem Sec4_Mul_pow2 {M N : ℕ} (h : M ≤ N) : Sec4_Mul (1 / 2 ^ N : ℝ) (1 / 2 ^ M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨2 ^ d, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

/-- `w_t` divides `ρ_t / 2`, so the cells and their halves are cut into columns of width `w`. -/
theorem Sec4_w_rho (k t : ℕ) : Sec4_Mul (Par.w k t) (Par.rho k t / 2) := by
  rw [Sec4_w_pow, Sec4_rho_pow, Sec4_half_pow]
  exact Sec4_Mul_pow2 (by omega)

/-- `w_t` divides `H_t / 2`. -/
theorem Sec4_w_H (k t : ℕ) : Sec4_Mul (Par.w k t) (Par.H k t / 2) := by
  rw [Sec4_w_pow, Sec4_H_pow, Sec4_half_pow]
  exact Sec4_Mul_pow2 (by omega)

/-- `τ` divides `H_t / 2` for `t ≤ J + Q`, so the shifts by `H/2` map `F` to itself (tex 251). -/
theorem Sec4_tau_H {k J t : ℕ} (ht : t ≤ J + Par.Q k) : Sec4_Mul (Par.tau k J) (Par.H k t / 2) := by
  rw [Sec4_tau_pow, Sec4_H_pow, Sec4_half_pow]
  rw [Sec4_Q_eq] at ht
  exact Sec4_Mul_pow2 (by omega)

/-- `τ` divides `w_t` for `t ≤ J + Q`. -/
theorem Sec4_tau_w {k J t : ℕ} (ht : t ≤ J + Par.Q k) : Sec4_Mul (Par.tau k J) (Par.w k t) := by
  rw [Sec4_tau_pow, Sec4_w_pow]
  rw [Sec4_Q_eq] at ht
  exact Sec4_Mul_pow2 (by omega)

/-- `e_t` divides `w_t`. -/
theorem Sec4_e_w (k t : ℕ) : Sec4_Mul (Par.e k t) (Par.w k t) := by
  rw [Sec4_e_pow, Sec4_w_pow]
  exact Sec4_Mul_pow2 (by omega)

/-- `2 ρ_{t+Q}` divides `e_t` (tex 259). -/
theorem Sec4_rhoQ_e (k t : ℕ) : Sec4_Mul (2 * Par.rho k (t + Par.Q k)) (Par.e k t) := by
  rw [Sec4_rho_pow, Sec4_e_pow, Sec4_Q_eq,
    show t + (20 * k + 480) + 2 * k = (t + 22 * k + 479) + 1 by omega, Sec4_two_mul_pow]
  exact Sec4_Mul_pow2 (by omega)

/-- `2 ρ_{t+Q}` divides `H_{t+Q} / 2` (tex 259). -/
theorem Sec4_rhoQ_HQ (k t : ℕ) (hk : 2 ≤ k) :
    Sec4_Mul (2 * Par.rho k (t + Par.Q k)) (Par.H k (t + Par.Q k) / 2) := by
  rw [Sec4_rho_pow, Sec4_H_pow, Sec4_Q_eq, Sec4_half_pow,
    show t + (20 * k + 480) + 2 * k = (t + 22 * k + 479) + 1 by omega, Sec4_two_mul_pow]
  exact Sec4_Mul_pow2 (by omega)

/-- `τ` divides `V e_t / 2` for `t ≤ J` (tex 395). -/
theorem Sec4_tau_Ve {k J t : ℕ} (ht : t ≤ J) :
    Sec4_Mul (Par.tau k J) (Par.V k * Par.e k t / 2) := by
  have e : Par.V k * Par.e k t / 2 = 1 / 2 ^ (t + 7 * k + 145) := by
    rw [Sec4_V_pow, Sec4_e_pow,
      show t + 9 * k + 168 = (t + 7 * k + 144) + (2 * k + 24) by omega, pow_add,
      show t + 7 * k + 145 = (t + 7 * k + 144) + 1 by omega, pow_succ]
    field_simp
    rw [show t + 7 * k + 144 + (2 * k + 24) =
      (t + 7 * k + 144 + 1) + (2 * k + 23) by omega]
    simp only [pow_add]
    ring
  rw [e, Sec4_tau_pow]
  exact Sec4_Mul_pow2 (by omega)

/-! ### The last steps (tex 251) -/

/-- For `J ≤ t ≤ J + Q`, `τ = H_t / 2^n` with `1 ≤ n ≤ 32 Λ`. -/
theorem Sec4_last_exp {k J t : ℕ} (hJ : J ≤ t) (ht : t ≤ J + Par.Q k) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 32 * Par.Lambda k ∧ Par.tau k J = Par.H k t / 2 ^ n := by
  rw [Sec4_Q_eq] at ht
  refine ⟨J + 32 * k + 744 - t, by omega, by simp only [Par.Lambda]; omega, ?_⟩
  rw [Sec4_tau_pow, Sec4_H_pow, div_div, ← pow_add]
  congr 2
  omega

theorem Sec4_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

/-- `32 Λ ≤ V`. -/
theorem Sec4_lam_V (k : ℕ) : 32 * (Par.Lambda k : ℝ) ≤ Par.V k := by
  have h1 := Sec4_lt_two_pow k
  have hn : 32 * (24 + k) ≤ 2 ^ (2 * k + 24) := by
    rw [show 2 * k + 24 = k + k + 24 by omega, pow_add, pow_add]
    have hX : 1 ≤ 2 ^ k := by omega
    nlinarith
  rw [Sec4_V_pow, Par.Lambda]
  exact_mod_cast hn

/-- `32 Λ w_t ≤ H_t` (tex 251). -/
theorem Sec4_lam_w (k t : ℕ) : 32 * (Par.Lambda k : ℝ) * Par.w k t ≤ Par.H k t := by
  rw [← Sec4_Vw]
  exact mul_le_mul_of_nonneg_right (Sec4_lam_V k) (Sec4_w_pos k t).le

end TwoThirds
