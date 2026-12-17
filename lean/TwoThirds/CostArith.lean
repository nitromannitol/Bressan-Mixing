import TwoThirds.Statements

/-!
# The arithmetic of the cost bound of Section 4

The numerical inequalities of Section 4 of the paper (`.tex` lines 397-428), with the parameters
of lines 216-224: (4.1) `e.birth`, (4.3) `e.entries`, the cost of the leaves, the final sum, the
bound `Λ ≤ C log m` and `τ ≤ 2^{-J}`. The counting of the tree is not here.
-/

noncomputable section

namespace TwoThirds

/-! ## The parameters -/

theorem Cost_m_pos (k : ℕ) : 0 < Par.m k := by simp only [Par.m]; positivity

theorem Cost_one_le_m (k : ℕ) : 1 ≤ Par.m k := one_le_pow₀ (by norm_num)

theorem Cost_K_pos (k : ℕ) : 0 < Par.K k := by simp only [Par.K, Par.m]; positivity

theorem Cost_m_le_K (k : ℕ) : Par.m k ≤ Par.K k := by
  have := Cost_m_pos k
  simp only [Par.K]; nlinarith

/-- `K = 2^Λ`. -/
theorem Cost_K_eq (k : ℕ) : Par.K k = 2 ^ Par.Lambda k := by
  simp only [Par.K, Par.m, Par.Lambda]; rw [pow_add]

theorem Cost_one_le_Lambda (k : ℕ) : (1 : ℝ) ≤ Par.Lambda k := by
  simp only [Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `Λ ≤ m` for `k ≥ 5`. -/
theorem Cost_Lambda_le_m (k : ℕ) (hk : 5 ≤ k) : (Par.Lambda k : ℝ) ≤ Par.m k := by
  have h : 24 + k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  simp only [Par.Lambda, Par.m]; exact_mod_cast h

/-- `Λ ≤ 37 log m` for `k ≥ 1`. -/
theorem Cost_Lambda_le_log (k : ℕ) (hk : 1 ≤ k) :
    (Par.Lambda k : ℝ) ≤ 37 * Real.log ((2 : ℝ) ^ k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.log_pow]
  simp only [Par.Lambda]; push_cast
  linarith [Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (by positivity : (0 : ℝ) ≤ k)]

/-! ## (4.1) `e.birth`, tex 405 -/

theorem Cost_pow_clog_le (n : ℕ) (hn : 2 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h0 : Nat.clog 2 n = 0
  · rw [h0, pow_zero]; omega
  have hlt : 2 ^ (Nat.clog 2 n).pred < n :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  omega

theorem Cost_w_pos (k t : ℕ) : 0 < Par.w k t := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity

theorem Cost_rho_pos (k t : ℕ) : 0 < Par.rho k t := by
  simp only [Par.rho, Par.H, Par.m]; positivity

/-- `g_t ≤ 400 Λ w_t` (tex 405). -/
theorem Cost_g_le (k t : ℕ) : Par.g k t ≤ 400 * Par.Lambda k * Par.w k t := by
  have hw := Cost_w_pos k t
  have h := Cost_pow_clog_le (400 * Par.Lambda k) (by simp only [Par.Lambda]; omega)
  have h' : (2 : ℝ) ^ Nat.clog 2 (400 * Par.Lambda k) ≤ 2 * (400 * (Par.Lambda k : ℝ)) := by
    exact_mod_cast h
  have h'' := mul_le_mul_of_nonneg_right h' (div_nonneg hw.le (by norm_num : (0 : ℝ) ≤ 2))
  simp only [Par.g]
  linarith

/-- (4.1) `e.birth` (tex 405): `Σ_{t<J} (8/7)(1/ρ_t)(3w_t + 4g_t) ≤ 2000 J Λ/K`. -/
theorem Cost_birth (k J : ℕ) :
    ∑ t ∈ Finset.range J, (8 / 7) * (1 / Par.rho k t) * (3 * Par.w k t + 4 * Par.g k t) ≤
      2000 * J * Par.Lambda k / Par.K k := by
  have hK := Cost_K_pos k
  have hΛ := Cost_one_le_Lambda k
  have hterm : ∀ t ∈ Finset.range J,
      (8 / 7) * (1 / Par.rho k t) * (3 * Par.w k t + 4 * Par.g k t) ≤
        2000 * Par.Lambda k / Par.K k := by
    intro t _
    have hρ := Cost_rho_pos k t
    have hρ' := hρ.ne'
    have hK' := hK.ne'
    have hg := Cost_g_le k t
    have e : (8 / 7) * (1 / Par.rho k t) *
        (3 * Par.w k t + 4 * (400 * Par.Lambda k * Par.w k t)) =
          (8 / 7) * (3 + 1600 * Par.Lambda k) / Par.K k := by
      simp only [Par.w]; field_simp; ring
    calc _ ≤ (8 / 7) * (1 / Par.rho k t) *
          (3 * Par.w k t + 4 * (400 * Par.Lambda k * Par.w k t)) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (by norm_num) (one_div_nonneg.2 hρ.le))
      _ = _ := e
      _ ≤ 2000 * Par.Lambda k / Par.K k := div_le_div_of_nonneg_right (by linarith) hK.le
  calc _ ≤ ∑ t ∈ Finset.range J, 2000 * (Par.Lambda k : ℝ) / Par.K k := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## (4.3) `e.entries`, tex 409-411 -/

/-- `H_{s+Q} = H_s / K^20`, since `2^Q = K^20`. -/
theorem Cost_H_add_Q (k s : ℕ) : Par.H k (s + Par.Q k) = Par.H k s / Par.K k ^ 20 := by
  rw [Cost_K_eq, ← pow_mul]
  simp only [Par.H, Par.Q]
  rw [pow_add, mul_comm (Par.Lambda k) 20]
  simp only [div_pow, one_pow]
  have := Cost_m_pos k
  field_simp

/-- `H_t / e_{t-Q} = m K^{-13}` (tex 409). -/
theorem Cost_H_div_e (k s : ℕ) :
    Par.H k (s + Par.Q k) / Par.e k s = Par.m k / Par.K k ^ 13 := by
  have hK := (Cost_K_pos k).ne'
  have hm := (Cost_m_pos k).ne'
  have hH : Par.H k s ≠ 0 := by simp only [Par.H, Par.m]; positivity
  rw [Cost_H_add_Q]
  simp only [Par.e, Par.w, Par.rho]
  field_simp

/-- `m K^{-13} ≤ K^{-12}` (tex 409). -/
theorem Cost_mK13_le (k : ℕ) : Par.m k / Par.K k ^ 13 ≤ 1 / Par.K k ^ 12 := by
  have hK := Cost_K_pos k
  rw [div_le_div_iff₀ (pow_pos hK 13) (pow_pos hK 12), one_mul, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (Cost_m_le_K k) (pow_pos hK 12).le

/-- (4.3) `e.entries` (tex 409-411). `E t` is the number of sequences of index `t` that are
`refine_0(𝒮₀)` or occur in a move `finish`. There is one of index `0`, and none of index
`0 < t < Q`. Those of index `s + Q` are made at index `s` and have active width at least `e_s`
and at most `1` in all, so `E_{s+Q} e_s ≤ 1`. Then `Σ_{t<J} E_t H_t ≤ 1/m + J K^{-12}`. -/
theorem Cost_entries (k J : ℕ) (E : ℕ → ℝ) (hE0 : E 0 ≤ 1)
    (hsmall : ∀ t, 0 < t → t < Par.Q k → E t = 0)
    (hbig : ∀ s, E (s + Par.Q k) * Par.e k s ≤ 1) :
    ∑ t ∈ Finset.range J, E t * Par.H k t ≤ 1 / Par.m k + J * (1 / Par.K k ^ 12) := by
  have hm := Cost_m_pos k
  have hK := Cost_K_pos k
  have hK12 : 0 ≤ 1 / Par.K k ^ 12 := (one_div_pos.2 (pow_pos hK 12)).le
  have hterm : ∀ i ∈ Finset.range J, E (i + 1) * Par.H k (i + 1) ≤ 1 / Par.K k ^ 12 := by
    intro i _
    by_cases hi : i + 1 < Par.Q k
    · rw [hsmall (i + 1) (by omega) hi, zero_mul]; exact hK12
    · obtain ⟨s, hs⟩ : ∃ s, i + 1 = s + Par.Q k := ⟨i + 1 - Par.Q k, by omega⟩
      have he : 0 < Par.e k s := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
      rw [hs, show E (s + Par.Q k) * Par.H k (s + Par.Q k) =
          E (s + Par.Q k) * Par.e k s * (Par.H k (s + Par.Q k) / Par.e k s) by
            field_simp, Cost_H_div_e]
      calc _ ≤ 1 * (Par.m k / Par.K k ^ 13) :=
            mul_le_mul_of_nonneg_right (hbig s) (div_nonneg hm.le (pow_pos hK 13).le)
        _ ≤ _ := by rw [one_mul]; exact Cost_mK13_le k
  rcases J with _ | J
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    exact div_nonneg zero_le_one hm.le
  · rw [Finset.sum_range_succ']
    have hH0 : Par.H k 0 = 1 / Par.m k := by simp [Par.H]
    have h0 : E 0 * Par.H k 0 ≤ 1 / Par.m k := by
      rw [hH0]
      calc E 0 * (1 / Par.m k) ≤ 1 * (1 / Par.m k) :=
            mul_le_mul_of_nonneg_right hE0 (div_nonneg zero_le_one hm.le)
        _ = _ := one_mul _
    have hs : ∑ i ∈ Finset.range J, E (i + 1) * Par.H k (i + 1) ≤ J * (1 / Par.K k ^ 12) := by
      calc _ ≤ ∑ i ∈ Finset.range J, 1 / Par.K k ^ 12 :=
            Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.2
              (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

/-! ## The leaves, tex 401 -/

/-- `40 V = 40 · 2^24 m²` (tex 401). -/
theorem Cost_leaves (k : ℕ) : 40 * Par.V k = 40 * 2 ^ 24 * Par.m k ^ 2 := by
  simp only [Par.V, Par.K]; ring

/-! ## `τ ≤ 2^{-J}`, tex 224 -/

/-- `τ = 1/2^n` with `n ≥ J`, so `1/τ` is a power of two and `τ ≤ 2^{-J}` (tex 224). -/
theorem Cost_tau (k J : ℕ) :
    ∃ n : ℕ, J ≤ n ∧ Par.tau k J = 1 / 2 ^ n ∧ 1 / Par.tau k J = ((2 ^ n : ℕ) : ℝ) ∧
      Par.tau k J ≤ (1 / 2) ^ J := by
  have e : Par.tau k J = 1 / 2 ^ (J + Par.Q k + 2 * k + 11 * (24 + k)) := by
    simp only [Par.tau, Par.w, Par.rho, Par.H, Par.K, Par.m]
    simp only [div_pow, one_pow]
    field_simp
    ring
  refine ⟨J + Par.Q k + 2 * k + 11 * (24 + k), by omega, e, ?_, ?_⟩
  · rw [e]; push_cast; field_simp
  · rw [e, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ## The final sum, tex 420-427 -/

/-- The final sum of Section 4 (tex 420-427). With `M ≤ c JΛ/K` (4.1), `R ≤ c(1/m² + JΛ/K)` (4.4),
and costs `cΛ²R` (trim), `c JΛ³/K` (Lemma 3.1), `c(J/m + 1/m + JK^{-12} + ΛR)` (slides and ends),
`cΛ²M` (gather) and `40 · 2^24 m²` (leaves), the total is at most `C(m² + JΛ³/m)`. -/
theorem Cost_final (m K Λ J c M R total : ℝ) (hm1 : 1 ≤ m) (hmK : m ≤ K) (hΛ1 : 1 ≤ Λ)
    (hΛm : Λ ≤ m) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (hM : M ≤ c * (J * Λ / K)) (hR : R ≤ c * (1 / m ^ 2 + J * Λ / K))
    (htot : total ≤ c * Λ ^ 2 * R + c * (J * Λ ^ 3 / K) +
      c * (J / m + 1 / m + J / K ^ 12 + Λ * R) + c * Λ ^ 2 * M + 40 * 2 ^ 24 * m ^ 2) :
    total ≤ (40 * 2 ^ 24 + 3 * c ^ 2 + 3 * c) * (m ^ 2 + J * Λ ^ 3 / m) := by
  have hm0 : 0 < m := by linarith
  have hK0 : 0 < K := by linarith
  have hJΛ3 : 0 ≤ J * Λ ^ 3 := by positivity
  set B := J * Λ ^ 3 / m with hB
  set A := m ^ 2 with hA
  have hB0 : 0 ≤ B := by positivity
  have hA1 : 1 ≤ A := by nlinarith
  -- `JΛ³/K ≤ B`, `JΛ²/K ≤ B`, `J/m ≤ B`, `J/K^12 ≤ B`
  have f1 : J * Λ ^ 3 / K ≤ B := div_le_div_of_nonneg_left hJΛ3 hm0 hmK
  have hΛ2 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ1
  have f2 : J * Λ ^ 2 / K ≤ B :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ2 hJ) hK0.le) f1
  have f6 : J / m ≤ B :=
    div_le_div_of_nonneg_right (by nlinarith) hm0.le
  have hK12 : m ≤ K ^ 12 := le_trans hmK (le_self_pow₀ (by linarith) (by norm_num))
  have f8 : J / K ^ 12 ≤ B := le_trans (div_le_div_of_nonneg_left hJ hm0 hK12) f6
  have f7 : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1
  have f4 : Λ ^ 2 / m ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (by linarith) hΛm 2
  have f9 : Λ / m ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  -- `Λ²R ≤ c(1 + B)`, `ΛR ≤ c(1 + B)`, `Λ²M ≤ cB`
  have eR1 : Λ ^ 2 * R ≤ c * (1 + B) := by
    calc Λ ^ 2 * R ≤ Λ ^ 2 * (c * (1 / m ^ 2 + J * Λ / K)) :=
          mul_le_mul_of_nonneg_left hR (sq_nonneg Λ)
      _ = c * (Λ ^ 2 / m ^ 2 + J * Λ ^ 3 / K) := by ring
      _ ≤ c * (1 + B) := mul_le_mul_of_nonneg_left (add_le_add f4 f1) hc
  have eR2 : Λ * R ≤ c * (1 + B) := by
    calc Λ * R ≤ Λ * (c * (1 / m ^ 2 + J * Λ / K)) :=
          mul_le_mul_of_nonneg_left hR (by linarith)
      _ = c * (Λ / m ^ 2 + J * Λ ^ 2 / K) := by ring
      _ ≤ c * (1 + B) := mul_le_mul_of_nonneg_left (add_le_add f9 f2) hc
  have eM : Λ ^ 2 * M ≤ c * B := by
    calc Λ ^ 2 * M ≤ Λ ^ 2 * (c * (J * Λ / K)) := mul_le_mul_of_nonneg_left hM (sq_nonneg Λ)
      _ = c * (J * Λ ^ 3 / K) := by ring
      _ ≤ c * B := mul_le_mul_of_nonneg_left f1 hc
  have p1 := mul_le_mul_of_nonneg_left eR1 hc
  have p2 := mul_le_mul_of_nonneg_left f1 hc
  have p3 := mul_le_mul_of_nonneg_left f6 hc
  have p4 := mul_le_mul_of_nonneg_left f7 hc
  have p5 := mul_le_mul_of_nonneg_left f8 hc
  have p6 := mul_le_mul_of_nonneg_left eR2 hc
  have p7 := mul_le_mul_of_nonneg_left eM hc
  have q1 := mul_le_mul_of_nonneg_left hA1 (sq_nonneg c)
  have q2 := mul_le_mul_of_nonneg_left hA1 hc
  have q3 := mul_nonneg (sq_nonneg c) hB0
  have q4 := mul_nonneg hc hB0
  nlinarith

end TwoThirds
