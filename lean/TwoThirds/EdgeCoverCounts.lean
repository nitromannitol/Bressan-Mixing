import TwoThirds.EdgeCoverBudget
import TwoThirds.Sec4_Arith

/-! ## The three square counts in the cyclic cover at one center -/

noncomputable section
namespace TwoThirds.EdgeCover

def W (k : ℕ) := 145 + 6*k
def P (k i : ℕ) := W k + 12 + (i+1)
def N (k t : ℕ) : ℕ := 2^(t + 9*k + 169)
def periods (k t i : ℕ) : ℕ := 2^(t+k+(k-i-1)+1)
def halfExp (k i j : ℕ) := 3 + max (W k) (P k i - j)

def box (k t count n : ℕ) : ℝ :=
  (count : ℝ) * ((2 : ℝ)^n * (Par.e k t / 2))^2

def strip (k t : ℕ) : ℝ := box k t (N k t / 2^(W k + 3)) (W k + 3)

def fixed (k t i : ℕ) : ℝ :=
  box k t (periods k t i * (2 * 2^(P k i) / 2^(P k i + 3) + 2)) (P k i + 3)

def half (k t i j : ℕ) : ℝ :=
  box k t (periods k t i * 2^j * (2^(P k i) / 2^(halfExp k i j) + 2)) (halfExp k i j)

theorem exponents {k i : ℕ} (hi : i < k-2) (j : ℕ) :
    W k + 3 ≤ 8 * Par.Lambda k ∧ P k i + 3 ≤ 8 * Par.Lambda k ∧
      halfExp k i j ≤ 8 * Par.Lambda k := by
  unfold halfExp P W Par.Lambda
  omega

theorem N_tile (k t : ℕ) : (N k t : ℝ) * (Par.e k t / 2) = 1 := by
  rw [N, Sec4_e_pow, Sec4_half_pow, Nat.cast_pow, Nat.cast_ofNat,
    show t + 9*k + 168 + 1 = t + 9*k + 169 by omega]
  field_simp

theorem W_tile (k t : ℕ) : (2 : ℝ)^W k * (Par.e k t / 2) = Par.w k t := by
  rw [Sec4_e_pow, Sec4_half_pow, Sec4_w_pow,
    show t + 9*k + 168 + 1 = W k + (t + 3*k + 24) by unfold W; omega, pow_add]
  field_simp

theorem P_tile (k t i : ℕ) : (2 : ℝ)^P k i * (Par.e k t / 2) = edgeP k t (i+1) := by
  rw [Edge_P_eq, ← W_tile, P, pow_add, pow_add]
  ring

theorem periods_mul {k i : ℕ} (t : ℕ) (hi : i < k-2) :
    (periods k t i : ℝ) * edgeD k t (i+1) = 1 := by
  rw [periods, Nat.cast_pow, Nat.cast_ofNat, edgeD, Sec4_rho_pow]
  rw [← mul_div_assoc, ← mul_assoc, ← pow_add,
    show t+k+(k-i-1)+1+(i+1) = t+2*k+1 by omega, pow_succ]
  field_simp

theorem count_le (count n : ℕ) (s : ℝ) :
    ((count / 2^n : ℕ) : ℝ) * ((2 : ℝ)^n * s)^2 ≤
      ((count : ℝ) * s) * ((2 : ℝ)^n * s) := by
  have h : ((count / 2^n : ℕ) : ℝ) * (2 : ℝ)^n ≤ count := by
    exact_mod_cast Nat.div_mul_le_self count (2^n)
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^n) (sq_nonneg s))]

theorem strip_le (k t : ℕ) : strip k t ≤ 8 * Par.w k t := by
  unfold strip box
  refine (count_le _ _ _).trans_eq ?_
  rw [N_tile, ← W_tile, pow_add]
  ring

theorem band {k t i j r a n : ℕ}
    (hn : (r : ℝ) * (edgeD k t (i+1) / 2^j) = 1)
    (ha : (a : ℝ) * (Par.e k t / 2) ≤ 2 * edgeP k t (i+1))
    (hp : (2 : ℝ)^n * (Par.e k t / 2) ≤ 8 * edgeP k t (i+1))
    (hu : (2 : ℝ)^n * (Par.e k t / 2) ≤ 8 * (edgeP k t (i+1) / 2^j + Par.w k t)) :
    box k t (r * (a / 2^n + 2)) n ≤ 192 * Edge_cover_term k t (i+1) j := by
  have := Sec4_e_pos k t
  refine le_trans ?_ (Edge_cover_band hn ha (by positivity) hp hu)
  rw [box, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (count_le _ _ _) le_rfl) (Nat.cast_nonneg _)

theorem fixed_le {k i : ℕ} (t : ℕ) (hi : i < k-2) :
    fixed k t i ≤ 192 * Edge_cover_term k t (i+1) 0 := by
  unfold fixed
  apply band
  · simpa using periods_mul t hi
  · push_cast
    rw [mul_assoc, P_tile]
  · rw [pow_add, mul_right_comm, P_tile]
    norm_num
    exact le_of_eq (mul_comm _ _)
  · rw [pow_add, mul_right_comm, P_tile, pow_zero, div_one]
    linarith [Edge_w_pos k t]

theorem half_side (k t i j : ℕ) :
    (2 : ℝ)^halfExp k i j * (Par.e k t / 2) =
      8 * max (Par.w k t) (edgeP k t (i+1) / 2^j) := by
  have he := Sec4_e_pos k t
  rw [halfExp, pow_add, mul_assoc, show (2 : ℝ)^3 = 8 by norm_num]
  congr 1
  by_cases h : j ≤ P k i
  · have e : edgeP k t (i+1) / 2^j = (2 : ℝ)^(P k i-j) * (Par.e k t / 2) := by
      rw [← P_tile, ← Nat.sub_add_cancel h, pow_add, Nat.add_sub_cancel]
      field_simp
    rw [e, ← W_tile, ← max_mul_of_nonneg _ _ (by positivity : 0 ≤ Par.e k t / 2)]
    rcases le_total (W k) (P k i-j) with h' | h'
    · rw [max_eq_right h', max_eq_right (pow_le_pow_right₀ (by norm_num) h')]
    · rw [max_eq_left h', max_eq_left (pow_le_pow_right₀ (by norm_num) h')]
  · have e : edgeP k t (i+1) / 2^j ≤ Par.w k t := by
      rw [div_le_iff₀ (by positivity), ← W_tile, ← P_tile, mul_right_comm, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    rw [max_eq_left (show P k i-j ≤ W k by omega), W_tile, max_eq_left e]

theorem half_le {k i : ℕ} (t j : ℕ) (hi : i < k-2) :
    half k t i j ≤ 192 * Edge_cover_term k t (i+1) j := by
  have hw := Edge_w_pos k t
  have hp : Par.w k t ≤ edgeP k t (i+1) := by
    rw [Edge_P_eq]
    exact le_mul_of_one_le_left hw.le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by norm_num))
  have hx := hw.trans_le hp
  unfold half
  apply band
  · push_cast
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), periods_mul t hi]
  · push_cast
    rw [P_tile]
    linarith
  · rw [half_side]
    exact mul_le_mul_of_nonneg_left (max_le hp (div_le_self hx.le
      (one_le_pow₀ (by norm_num)))) (by norm_num)
  · rw [half_side]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right hw.le)

theorem bound {k : ℕ} (t : ℕ) (hk : 3 ≤ k) :
    strip k t + ∑ i ∈ Finset.range (k-2), (fixed k t i +
      4 * ∑ j ∈ Finset.range (11+k), half k t i j) ≤
      3080 * Par.w k t * (Par.Lambda k : ℝ) := by
  have hs : (∑ i ∈ Finset.range (k-2), (fixed k t i +
      4 * ∑ j ∈ Finset.range (11+k), half k t i j)) ≤
      768 * ∑ i ∈ Finset.range (k-2), (Edge_cover_term k t (i+1) 0 +
        ∑ j ∈ Finset.range (11+k), Edge_cover_term k t (i+1) j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have he := Finset.mem_range.mp hi
    have hh := Finset.sum_le_sum (s := Finset.range (11+k))
      (fun j _ => half_le t j he)
    rw [← Finset.mul_sum] at hh
    have hx : 0 ≤ fixed k t i := by unfold fixed box; positivity
    linarith only [fixed_le t he, hh, hx]
  have hl : 1 ≤ (Par.Lambda k : ℝ) := by
    exact_mod_cast (show 1 ≤ Par.Lambda k by unfold Par.Lambda; omega)
  linarith only [hs, strip_le k t, Edge_cover_sum t (by omega : 2 ≤ k),
    le_mul_of_one_le_right (Edge_w_pos k t).le hl]

end TwoThirds.EdgeCover
