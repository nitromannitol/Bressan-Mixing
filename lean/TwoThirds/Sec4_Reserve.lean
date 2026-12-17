import TwoThirds.CostArith
import TwoThirds.Sec4_Width

/-!
# The reserve columns in the reassembly

A vertical exchange consumes two parts from a reserve, with total width `2 w_t`. Each
reserve supplies at most `4 Λ` exchanges. The remaining part is positive, is still an
integer multiple of `e_t`, and is finished after the exchanges. Thus the actual calls
on either reserve have total width `g_t`.
-/

noncomputable section

namespace TwoThirds

theorem Sec4_g_lower (k t : ℕ) :
    200 * (Par.Lambda k : ℝ) * Par.w k t ≤ Par.g k t := by
  have h : (400 * (Par.Lambda k : ℝ)) ≤ (2 : ℝ) ^ Nat.clog 2 (400 * Par.Lambda k) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (400 * Par.Lambda k)
  rw [Par.g]
  nlinarith [mul_le_mul_of_nonneg_right h (Sec4_w_pos k t).le]

theorem Sec4_g_upper {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    Par.g k t ≤ Par.rho k t / 8192 := by
  calc
    Par.g k t ≤ 400 * (Par.Lambda k : ℝ) * Par.w k t := Cost_g_le k t
    _ ≤ 400 * Par.m k * Par.w k t := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Cost_Lambda_le_m k hk) (by norm_num))
        (Sec4_w_pos k t).le
    _ ≤ Par.rho k t / 8192 := by
      rw [Sec4_rho_Kw, Par.K]
      nlinarith [mul_nonneg (Sec4_m_pos k).le (Sec4_w_pos k t).le]

theorem Sec4_g_mul_half_w (k t : ℕ) : Sec4_Mul (Par.w k t / 2) (Par.g k t) := by
  refine ⟨2 ^ Nat.clog 2 (400 * Par.Lambda k), ?_⟩
  simp [Par.g]

theorem Sec4_half_w_mul_e (k t : ℕ) : Sec4_Mul (Par.e k t) (Par.w k t / 2) := by
  rw [Sec4_e_pow, Sec4_w_pow, Sec4_half_pow]
  exact Sec4_Mul_pow2 (by omega)

private theorem Sec4_Mul.list_sum {e : ℝ} :
    ∀ l : List ℝ, (∀ x ∈ l, Sec4_Mul e x) → Sec4_Mul e l.sum
  | [], _ => Sec4_Mul.zero e
  | x :: l, h =>
    (h x List.mem_cons_self).add (Sec4_Mul.list_sum l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The widths of the two calls realizing a vertical exchange at offset `θ`. -/
def Sec4_exchangeWidths (k t : ℕ) (θ : ℝ) : List ℝ :=
  [2 * θ / Par.V k, 2 * (Par.H k t - θ) / Par.V k]

theorem Sec4_exchangeWidths_sum (k t : ℕ) (θ : ℝ) :
    (Sec4_exchangeWidths k t θ).sum = 2 * Par.w k t := by
  simp only [Sec4_exchangeWidths, List.sum_cons, List.sum_nil, add_zero]
  rw [← add_div, Sec4_Vw k t |>.symm]
  field_simp [(Sec4_V_pos k).ne']
  ring

/-- The parts are in the order in which the reserve supplies them, with its final remainder last. -/
def Sec4_reserveWidths (k t : ℕ) (offsets : List ℝ) : List ℝ :=
  let uses := offsets.flatMap (Sec4_exchangeWidths k t)
  uses ++ [Par.g k t - uses.sum]

theorem Sec4_reserveWidths_sum (k t : ℕ) (offsets : List ℝ) :
    (Sec4_reserveWidths k t offsets).sum = Par.g k t := by
  simp [Sec4_reserveWidths]

theorem Sec4_exchangeWidths_total (k t : ℕ) (offsets : List ℝ) :
    (offsets.flatMap (Sec4_exchangeWidths k t)).sum = offsets.length * (2 * Par.w k t) := by
  induction offsets with
  | nil => simp
  | cons θ offsets ih =>
    rw [List.flatMap_cons, List.sum_append, Sec4_exchangeWidths_sum, ih, List.length_cons]
    push_cast
    ring

/-- A reserve can supply the offsets of both adjacent calls of Lemma 3.2. Each emitted child
is at least as wide as `e_t`, including the child finishing the remainder. -/
theorem Sec4_reserveWidths_valid (k t : ℕ) (offsets : List ℝ)
    (hc : offsets.length ≤ 4 * Par.Lambda k)
    (ho : ∀ θ ∈ offsets, 0 < θ ∧ θ < Par.H k t ∧
      Sec4_Mul (Par.e k t) (2 * θ / Par.V k) ∧
      Sec4_Mul (Par.e k t) (2 * (Par.H k t - θ) / Par.V k)) :
    ∀ B ∈ Sec4_reserveWidths k t offsets, Par.e k t ≤ B ∧ Sec4_Mul (Par.e k t) B := by
  have hV := Sec4_V_pos k
  have he := Sec4_e_pos k t
  have huses : ∀ B ∈ offsets.flatMap (Sec4_exchangeWidths k t),
      0 < B ∧ Sec4_Mul (Par.e k t) B := by
    intro B hB
    obtain ⟨θ, hθ, hB⟩ := List.mem_flatMap.mp hB
    have h := ho θ hθ
    simp only [Sec4_exchangeWidths, List.mem_cons, List.mem_nil_iff, or_false] at hB
    obtain rfl | rfl := hB
    · exact ⟨div_pos (by linarith [h.1]) hV, h.2.2.1⟩
    · exact ⟨div_pos (by linarith [h.2.1]) hV, h.2.2.2⟩
  intro B hB
  have hpositive : 0 < B ∧ Sec4_Mul (Par.e k t) B := by
    rcases List.mem_append.mp hB with h | h
    · exact huses B h
    · obtain rfl := List.mem_singleton.mp h
      refine ⟨?_, (Sec4_half_w_mul_e k t).trans (Sec4_g_mul_half_w k t) |>.sub
        (Sec4_Mul.list_sum _ fun d hd => (huses d hd).2)⟩
      rw [Sec4_exchangeWidths_total]
      have hcount : (offsets.length : ℝ) ≤ 4 * (Par.Lambda k : ℝ) := by exact_mod_cast hc
      have hΛ : (0 : ℝ) < Par.Lambda k := lt_of_lt_of_le zero_lt_one (Cost_one_le_Lambda k)
      have hw := Sec4_w_pos k t
      nlinarith [Sec4_g_lower k t, mul_le_mul_of_nonneg_right hcount (show 0 ≤ 2 * Par.w k t by positivity),
        mul_pos hΛ hw]
  obtain ⟨i, hi⟩ := hpositive.2
  have hip : 0 < (i : ℝ) := pos_of_mul_pos_left (hi ▸ hpositive.1) he.le
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by exact_mod_cast hip)
  exact ⟨by rw [hi]; exact le_mul_of_one_le_left he.le hi1, hpositive.2⟩

end TwoThirds
