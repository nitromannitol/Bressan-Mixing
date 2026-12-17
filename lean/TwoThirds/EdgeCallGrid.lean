import TwoThirds.Edge5

/-! # The child grid for the calls in Lemma 3.1 -/

noncomputable section

namespace TwoThirds

/-- Coordinates on a grid of spacing `u`. -/
def Edge_onGrid (u x : ℝ) : Prop := ∃ i : ℤ, x = i * u

theorem Edge_onGrid_add {u x y : ℝ} (hx : Edge_onGrid u x) (hy : Edge_onGrid u y) :
    Edge_onGrid u (x + y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i + j, by push_cast; ring⟩

theorem Edge_onGrid_sub {u x y : ℝ} (hx : Edge_onGrid u x) (hy : Edge_onGrid u y) :
    Edge_onGrid u (x - y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i - j, by push_cast; ring⟩

theorem Edge_onGrid_e (e : ℝ) (n : ℕ) : Edge_onGrid (e / 2) (e * n) :=
  ⟨2 * (n : ℤ), by push_cast; ring⟩

theorem Edge_onGrid_twice_e (e : ℝ) (n : ℕ) : Edge_onGrid (e / 2) (2 * (e * n)) :=
  ⟨4 * (n : ℤ), by push_cast; ring⟩

/-- The width of one arm is a positive integer multiple of `e`. -/
theorem Edge_arm_width_eq (k t : ℕ) :
    Par.e k t * ((2 ^ (144 + 6 * k) : ℕ) : ℝ) = Par.w k t := by
  have hfactor : (2 : ℝ) ^ (144 + 6 * k) = (2 ^ 24 * 2 ^ k) ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  simp only [Edge_e_eq, Edge_m_eq, Nat.cast_pow, Nat.cast_ofNat, hfactor]
  exact div_mul_cancel₀ _ (by positivity)

/-- The extra syntactic restrictions on a child in the strong edge lemma. -/
def Edge_alignedCall (k t : ℕ) (S : Input) : Prop :=
  (∀ D ∈ S, ∃ i : ℤ, D.left = i * Par.rho k (t + Par.Q k)) ∧
    S.length = 1 ∧ Par.e k t ≤ activeWidth k (t + Par.Q k) S

theorem Edge_rho_child_dvd_half_e (k t : ℕ) :
    Par.e k t / 2 = (2 : ℝ) ^ (311 + 13 * k) * Par.rho k (t + Par.Q k) := by
  have h := Edge_rho'_e k t
  let N : ℝ := ((2 ^ (t + 2 * k + 7 * (24 + k)) : ℕ) : ℝ)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have he := Edge_inv_e k t
  change 1 / N = Par.e k t at he
  rw [← he, div_div, div_eq_iff (mul_ne_zero hN (by norm_num))]
  change 2 * Par.rho k (t + Par.Q k) * (N * (2 : ℝ) ^ (311 + 13 * k)) = 1 at h
  linear_combination -h

/-- Any finish whose left edge is on the tile grid gives one aligned child.
The positive integer width in units of `e` supplies the width lower bound. -/
theorem Edge_bare_call_grid {k t n nc : ℕ} {x : ℝ}
    (hx : Edge_onGrid (Par.e k t / 2) x) (hn : 1 ≤ n)
    (hw : activeWidth k (t + Par.Q k) [bareSegment x nc] = Par.e k t * n) :
    Edge_alignedCall k t [bareSegment x nc] := by
  refine ⟨?_, rfl, ?_⟩
  · intro D hD
    rw [List.mem_singleton] at hD
    subst D
    obtain ⟨i, hi⟩ := hx
    refine ⟨i * 2 ^ (311 + 13 * k), ?_⟩
    change x = _
    rw [hi, Edge_rho_child_dvd_half_e]
    push_cast
    ring
  · rw [hw]
    have he : 0 ≤ Par.e k t := by
      simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
      positivity
    exact le_mul_of_one_le_right he (by exact_mod_cast hn)

end TwoThirds
