import TwoThirds.EdgeStep4Cost
import TwoThirds.EdgeScales

/-! ## Total area in the correction cover

Each period may require two extra squares. The common upper bound by eight
times the original side pays for both, even late in the halving schedule.
-/

noncomputable section
namespace TwoThirds

def Edge_cover_term (k t i j : ℕ) : ℝ :=
  (edgeP k t i / 2 ^ j + Par.w k t) * edgeP k t i / (edgeD k t i / 2 ^ j)

theorem Edge_cover_band {k t i j nr : ℕ} {h S : ℝ}
    (hn : (nr : ℝ) * (edgeD k t i / 2 ^ j) = 1)
    (hh : h ≤ 2 * edgeP k t i) (hs : 0 ≤ S) (hp : S ≤ 8 * edgeP k t i)
    (hu : S ≤ 8 * (edgeP k t i / 2 ^ j + Par.w k t)) :
    (nr : ℝ) * (h * S + 2 * S ^ 2) ≤ 192 * Edge_cover_term k t i j := by
  have hw := Edge_w_pos k t
  have hm := Edge_m_pos k
  have hD : 0 < edgeD k t i / 2 ^ j := by rw [Edge_D_eq]; positivity
  have hP : 0 < edgeP k t i := by rw [Edge_P_eq]; positivity
  have hh' : h ≤ 8 * edgeP k t i := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hh' hs) le_rfl) (Nat.cast_nonneg nr)) ?_
  refine (Edge_repeat_area hD hn hs hp).trans ?_
  unfold Edge_cover_term
  rw [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hD).mpr
  linarith only [mul_le_mul_of_nonneg_right hu hP.le]

theorem Edge_cover_exponent {k t i n : ℕ} (hi : i ≤ k)
    (hs : (2 : ℝ)^n * (Par.e k t / 2) ≤ 8 * edgeP k t i) :
    n ≤ 7 * Par.Lambda k := by
  have hw := Edge_w_pos k t
  have he : 0 < Par.e k t := by rw [Edge_e_eq, Edge_m_eq]; positivity
  have e : (2 : ℝ)^(6 * Par.Lambda k + i + 16) * (Par.e k t / 2) =
      8 * edgeP k t i := by
    rw [Edge_e_eq, Edge_m_eq, Edge_P_eq, Par.Lambda, pow_add, pow_add, mul_comm 6,
      pow_mul, pow_add]
    field_simp
    ring
  rw [← e] at hs
  have hn := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (le_of_mul_le_mul_right hs (by positivity))
  unfold Par.Lambda at *
  omega

theorem Edge_cover_halves (k t i : ℕ) :
    ∑ j ∈ Finset.range (11+k), Edge_cover_term k t i j ≤
      edgeB k t i * (Par.Lambda k : ℝ) + Par.w k t := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (Edge_budget_halvings k t i)
  intro j _
  have hw := Edge_w_pos k t
  have hm := Edge_m_pos k
  have he : edgeP k t i / 2 ^ j =
      edgeB k t i * (edgeD k t i / 2 ^ j) / edgeP k t i := by
    rw [Edge_B_eq, Edge_D_eq, Edge_P_eq]
    field_simp
  rw [Edge_cover_term, he]

theorem Edge_cover_first {k t i : ℕ} (hi : i < k) :
    Edge_cover_term k t i 0 ≤ 2 * Par.w k t := by
  have hw := Edge_w_pos k t
  have hm := Edge_m_pos k
  have hP : Par.w k t ≤ edgeP k t i := by
    rw [Edge_P_eq]
    apply le_mul_of_one_le_left hw.le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hD : 0 < edgeD k t i := by rw [Edge_D_eq]; positivity
  have hp := hw.trans_le hP
  rw [Edge_cover_term, pow_zero, div_one, div_one]
  calc
    _ ≤ 2 * edgeP k t i ^ 2 / edgeD k t i :=
      (div_le_div_iff_of_pos_right hD).mpr (by nlinarith)
    _ ≤ _ := by rw [mul_div_assoc, Edge_P_sq]; gcongr; exact Edge_B_le k t i hi

theorem Edge_cover_sum {k : ℕ} (t : ℕ) (hk : 2 ≤ k) :
    ∑ a ∈ Finset.range (k-2), (Edge_cover_term k t (a+1) 0 +
      ∑ j ∈ Finset.range (11+k), Edge_cover_term k t (a+1) j) ≤
        4 * Par.w k t * (Par.Lambda k : ℝ) := by
  have hw := Edge_w_pos k t
  have hm := Edge_m_pos k
  have hd : 0 ≤ edgeDelta k t := div_nonneg hw.le hm.le
  have hn : ((k-2 : ℕ) : ℝ) ≤ Par.Lambda k := by
    exact_mod_cast (show k-2 ≤ Par.Lambda k by unfold Par.Lambda; omega)
  have hb := mul_le_mul_of_nonneg_right
    (show ∑ a ∈ Finset.range (k-2), edgeB k t (a+1) ≤ Par.w k t by
      linarith only [Edge_fill k t hk, hd])
    (Nat.cast_nonneg (Par.Lambda k) : (0 : ℝ) ≤ Par.Lambda k)
  calc
    _ ≤ ∑ a ∈ Finset.range (k-2), (2 * Par.w k t +
        (edgeB k t (a+1) * (Par.Lambda k : ℝ) + Par.w k t)) := by
      apply Finset.sum_le_sum
      intro a ha
      have := Finset.mem_range.mp ha
      exact add_le_add (Edge_cover_first (by omega)) (Edge_cover_halves k t _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul]
      linarith only [hb, mul_le_mul_of_nonneg_right hn hw.le]

end TwoThirds
