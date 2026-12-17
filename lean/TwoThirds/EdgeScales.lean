import TwoThirds.Statements

/-!
# The scales of the proof of Lemma 3.1

The numerical facts of the proof of Lemma 3.1 (`.tex` lines 274-300), with `m = 2^k`, `δ = w/m`
and, for `a = 2^i`, `D_a = aρ/2` (3.6), `b_a = 2aδ` and `p_a = 2D_a/√V`. The values
`a = 2, 4, …, m/4` of the paper are `a = 2^(i+1)` for `i < k - 2`.
-/

noncomputable section

namespace TwoThirds

/-- `δ = w/m`. -/
def edgeDelta (k t : ℕ) : ℝ := Par.w k t / Par.m k

/-- `D_a = aρ/2` for `a = 2^i`. -/
def edgeD (k t i : ℕ) : ℝ := 2 ^ i * Par.rho k t / 2

/-- `b_a = 2aδ` for `a = 2^i`. -/
def edgeB (k t i : ℕ) : ℝ := 2 * 2 ^ i * edgeDelta k t

/-- `p_a = 2D_a/√V` for `a = 2^i`. -/
def edgeP (k t i : ℕ) : ℝ := 2 * edgeD k t i / Real.sqrt (Par.V k)

/-! ## Normal forms -/

theorem Edge_m_eq (k : ℕ) : Par.m k = 2 ^ k := rfl

theorem Edge_m_pos (k : ℕ) : 0 < Par.m k := by rw [Edge_m_eq]; positivity

theorem Edge_w_pos (k t : ℕ) : 0 < Par.w k t := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Edge_m_eq]; positivity

theorem Edge_rho_eq (k t : ℕ) : Par.rho k t = 2 ^ 24 * Par.m k * Par.w k t := by
  have hm := (Edge_m_pos k).ne'
  simp only [Par.w, Par.K]; field_simp

theorem Edge_H_eq (k t : ℕ) : Par.H k t = Par.m k * Par.rho k t := by
  have hm := (Edge_m_pos k).ne'
  simp only [Par.rho]; field_simp

theorem Edge_V_eq (k : ℕ) : Par.V k = 2 ^ 24 * Par.m k ^ 2 := by
  simp only [Par.V, Par.K]; ring

theorem Edge_e_eq (k t : ℕ) : Par.e k t = Par.w k t / (2 ^ 24 * Par.m k) ^ 6 := by
  simp only [Par.e, Par.K]

theorem Edge_sqrtV (k : ℕ) : Real.sqrt (Par.V k) = 2 ^ 12 * Par.m k := by
  rw [Edge_V_eq, show (2 : ℝ) ^ 24 * Par.m k ^ 2 = (2 ^ 12 * Par.m k) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (by norm_num) (Edge_m_pos k).le)]

theorem Edge_D_eq (k t i : ℕ) : edgeD k t i = 2 ^ i * 2 ^ 23 * Par.m k * Par.w k t := by
  rw [edgeD, Edge_rho_eq]; ring

theorem Edge_B_eq (k t i : ℕ) : edgeB k t i = 2 * 2 ^ i * Par.w k t / Par.m k := by
  rw [edgeB, edgeDelta]; ring

theorem Edge_P_eq (k t i : ℕ) : edgeP k t i = 2 ^ i * 2 ^ 12 * Par.w k t := by
  have hm := (Edge_m_pos k).ne'
  rw [edgeP, Edge_sqrtV, Edge_D_eq]; field_simp <;> ring

/-! ## The facts of tex 274-288 -/

/-- `ρδ = 2^24 w²` (tex 274). -/
theorem Edge_rho_delta (k t : ℕ) : Par.rho k t * edgeDelta k t = 2 ^ 24 * Par.w k t ^ 2 := by
  have hm := (Edge_m_pos k).ne'
  rw [Edge_rho_eq, edgeDelta]; field_simp <;> ring

/-- `D_a = aδV/2` (3.6). -/
theorem Edge_D_eq' (k t i : ℕ) : edgeD k t i = 2 ^ i * edgeDelta k t * Par.V k / 2 := by
  have hm := (Edge_m_pos k).ne'
  rw [Edge_D_eq, edgeDelta, Edge_V_eq]; field_simp <;> ring

/-- `p_a = √(b_a D_a)` (3.6). -/
theorem Edge_P_sqrt (k t i : ℕ) : edgeP k t i = Real.sqrt (edgeB k t i * edgeD k t i) := by
  have hm := (Edge_m_pos k).ne'
  rw [Edge_B_eq, Edge_D_eq, Edge_P_eq,
    show 2 * 2 ^ i * Par.w k t / Par.m k * (2 ^ i * 2 ^ 23 * Par.m k * Par.w k t) =
      (2 ^ i * 2 ^ 12 * Par.w k t) ^ 2 by field_simp <;> ring,
    Real.sqrt_sq (mul_nonneg (by positivity) (Edge_w_pos k t).le)]

/-- `D_a/p_a = √V/2 = 2^(11+k)` (3.6). -/
theorem Edge_D_div_P (k t i : ℕ) :
    edgeD k t i / edgeP k t i = Real.sqrt (Par.V k) / 2 ∧
      Real.sqrt (Par.V k) / 2 = 2 ^ (11 + k) := by
  have hm := (Edge_m_pos k).ne'
  have hw := (Edge_w_pos k t).ne'
  rw [Edge_D_eq, Edge_P_eq, Edge_sqrtV, Edge_m_eq, pow_add]
  constructor
  · field_simp <;> ring
  · ring

/-- `p_a/b_a = √V/2` (3.6). -/
theorem Edge_P_div_B (k t i : ℕ) : edgeP k t i / edgeB k t i = Real.sqrt (Par.V k) / 2 := by
  have hm := (Edge_m_pos k).ne'
  have hw := (Edge_w_pos k t).ne'
  rw [Edge_P_eq, Edge_B_eq, Edge_sqrtV]; field_simp <;> ring

/-- `2 p_{m/4} < ρ/1000` (tex 280). -/
theorem Edge_P_small (k t : ℕ) : 2 * edgeP k t (k - 2) < Par.rho k t / 1000 := by
  have hw := Edge_w_pos k t
  have h1 : (2 : ℝ) ^ (k - 2) * Par.w k t ≤ 2 ^ k * Par.w k t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 2)) hw.le
  have h2 : 0 < (2 : ℝ) ^ k * Par.w k t := by positivity
  rw [Edge_P_eq, Edge_rho_eq, Edge_m_eq, lt_div_iff₀ (by norm_num)]
  linarith

/-- `D_a` divides `H/2` (tex 280). -/
theorem Edge_D_dvd (k t i : ℕ) (hi : i ≤ k) :
    ∃ N : ℕ, Par.H k t / 2 = N * edgeD k t i := by
  refine ⟨2 ^ (k - i), ?_⟩
  have h : (2 : ℝ) ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [Edge_H_eq, Edge_m_eq, h, edgeD]; push_cast; ring

/-- `p_a ρ/D_a = 2^13 w` (tex 280). -/
theorem Edge_P_rho (k t i : ℕ) : edgeP k t i * Par.rho k t / edgeD k t i = 2 ^ 13 * Par.w k t := by
  have hm := (Edge_m_pos k).ne'
  have hw := (Edge_w_pos k t).ne'
  rw [Edge_P_eq, Edge_rho_eq, Edge_D_eq]; field_simp <;> ring

/-- `p_a²/D_a = b_a` (tex 280). -/
theorem Edge_P_sq (k t i : ℕ) : edgeP k t i ^ 2 / edgeD k t i = edgeB k t i := by
  have hm := (Edge_m_pos k).ne'
  have hw := (Edge_w_pos k t).ne'
  rw [Edge_P_eq, Edge_D_eq, Edge_B_eq]; field_simp <;> ring

/-- `b_a ≤ w` for `a < m` (tex 280). -/
theorem Edge_B_le (k t i : ℕ) (hi : i < k) : edgeB k t i ≤ Par.w k t := by
  have hw := Edge_w_pos k t
  have h : (2 : ℝ) * 2 ^ i ≤ 2 ^ k := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hi
  rw [Edge_B_eq, Edge_m_eq, div_le_iff₀ (by positivity)]
  nlinarith

theorem Edge_geom (n : ℕ) : (4 : ℝ) + ∑ i ∈ Finset.range n, 2 * 2 ^ (i + 1) = 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- `4δ + Σ_a 2aδ = w` (tex 284). -/
theorem Edge_fill (k t : ℕ) (hk : 2 ≤ k) :
    4 * edgeDelta k t + ∑ i ∈ Finset.range (k - 2), edgeB k t (i + 1) = Par.w k t := by
  have hm := (Edge_m_pos k).ne'
  simp only [edgeB]
  rw [← Finset.sum_mul, ← add_mul, Edge_geom, Nat.sub_add_cancel hk, edgeDelta, ← Edge_m_eq]
  field_simp

/-- The widths `2p_a/V` are multiples of `e` (tex 288). -/
theorem Edge_P_mul_e (k t i : ℕ) : ∃ N : ℕ, 2 * edgeP k t i / Par.V k = N * Par.e k t := by
  refine ⟨2 ^ (i + 133 + 4 * k), ?_⟩
  have hw := (Edge_w_pos k t).ne'
  rw [Edge_P_eq, Edge_V_eq, Edge_e_eq, Edge_m_eq]; push_cast; field_simp <;> ring

/-! ## The budget (tex 274, 280, 288, 300) -/

/-- `Σ_a (p_aρ + p_a²Λ²)/D_a ≤ (2^13 + 1) w Λ³` (tex 280, 300). -/
theorem Edge_budget_squares (k t : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range (k - 2),
        (edgeP k t (i + 1) * Par.rho k t + edgeP k t (i + 1) ^ 2 * (Par.Lambda k : ℝ) ^ 2) /
          edgeD k t (i + 1) ≤ (2 ^ 13 + 1) * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
  set L : ℝ := (Par.Lambda k : ℝ)
  have hw := Edge_w_pos k t
  have hterm : ∀ i ∈ Finset.range (k - 2),
      (edgeP k t (i + 1) * Par.rho k t + edgeP k t (i + 1) ^ 2 * L ^ 2) / edgeD k t (i + 1) =
        2 ^ 13 * Par.w k t + edgeB k t (i + 1) * L ^ 2 := by
    intro i _
    rw [add_div, Edge_P_rho, mul_div_right_comm, Edge_P_sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul]
  have hδ : 0 ≤ edgeDelta k t := div_nonneg hw.le (Edge_m_pos k).le
  have hsum : ∑ i ∈ Finset.range (k - 2), edgeB k t (i + 1) ≤ Par.w k t := by
    linarith [Edge_fill k t hk]
  have hL1 : (1 : ℝ) ≤ L := by
    simp only [L, Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk2 : ((k - 2 : ℕ) : ℝ) ≤ L := by
    simp only [L]; exact_mod_cast (by simp only [Par.Lambda]; omega : k - 2 ≤ Par.Lambda k)
  have h1 := mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ 2 ^ 13 * Par.w k t)
  have h2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg L)
  have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by norm_num : 3 ≠ 0)) hw.le
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 3)) hw.le
  linarith

theorem Edge_geom_two (n : ℕ) : ∑ j ∈ Finset.range n, (2 : ℝ) ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, add_right_comm, ih]; ring

/-- The halvings of Step 2 for one `a` (tex 288, 300): `d` runs through `D_a/2^j` for
`j < log₂(D_a/p_a) = 11 + k`, with `u = b_a d/p_a`, and `Σ (u + w) p_a/d ≤ b_a Λ + w`. -/
theorem Edge_budget_halvings (k t i : ℕ) :
    ∑ j ∈ Finset.range (11 + k),
        (edgeB k t i * (edgeD k t i / 2 ^ j) / edgeP k t i + Par.w k t) * edgeP k t i /
          (edgeD k t i / 2 ^ j) ≤ edgeB k t i * (Par.Lambda k : ℝ) + Par.w k t := by
  have hm := (Edge_m_pos k).ne'
  have hw := Edge_w_pos k t
  have hw' := hw.ne'
  have hterm : ∀ j ∈ Finset.range (11 + k),
      (edgeB k t i * (edgeD k t i / 2 ^ j) / edgeP k t i + Par.w k t) * edgeP k t i /
          (edgeD k t i / 2 ^ j) = edgeB k t i + Par.w k t * 2 ^ j / (2 ^ 11 * Par.m k) := by
    intro j _
    rw [Edge_P_eq, Edge_D_eq, Edge_B_eq]; field_simp <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  have hg := Edge_geom_two (11 + k)
  have hm2 : (2 : ℝ) ^ (11 + k) = 2 ^ 11 * Par.m k := by rw [pow_add]; rfl
  have hb0 : 0 ≤ edgeB k t i := by
    rw [Edge_B_eq]; exact div_nonneg (by positivity) (Edge_m_pos k).le
  have h1 : ((11 + k : ℕ) : ℝ) * edgeB k t i ≤ (Par.Lambda k : ℝ) * edgeB k t i :=
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by simp only [Par.Lambda]; omega : 11 + k ≤ Par.Lambda k)) hb0
  have h2 : Par.w k t * (∑ j ∈ Finset.range (11 + k), (2 : ℝ) ^ j) / (2 ^ 11 * Par.m k) ≤
      Par.w k t := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (Edge_m_pos k))]
    exact mul_le_mul_of_nonneg_left (by linarith) hw.le
  linarith

end TwoThirds
