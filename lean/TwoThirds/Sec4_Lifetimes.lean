import TwoThirds.Sec4_Groups

/-!
# Lifetime bounds for the quantities charged in Section 4

An old finished column passes to precisely one cell at the next index. The grid then
shrinks until its half-width exceeds the retirement threshold. A gap containing a cell
retired at index `s` can only remain a short gap while its width is less than `H_t`.
-/

noncomputable section

namespace TwoThirds

theorem Sec4_rho_index_mono {k s t : ℕ} (hst : s ≤ t) : Par.rho k t ≤ Par.rho k s := by
  rw [Sec4_rho_pow, Sec4_rho_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Sec4_H_index_mono {k s t : ℕ} (hst : s ≤ t) : Par.H k t ≤ Par.H k s := by
  rw [Sec4_H_mrho, Sec4_H_mrho]
  exact mul_le_mul_of_nonneg_left (Sec4_rho_index_mono hst) (Sec4_m_pos k).le

/-- A finished column inherited from cell `j` passes to cell `2j`. Its half-width grows
only by the width of the new reserve. -/
theorem Sec4_nextSegment_inherited (k t : ℕ) (D : Segment) (j : ℕ) :
    (Sec4_nextSegment k t D).b (2 * j) = D.b j + Par.g k t := by
  simp only [Sec4_nextSegment, Tree_dHalf_odd]

/-- The other half of an old cell carries only newly created finished material. -/
theorem Sec4_nextSegment_new (k t : ℕ) (D : Segment) (j : ℕ) :
    (Sec4_nextSegment k t D).b (2 * j + 1) =
      (if j + 1 = D.n then 0 else 3 * Par.w k t / 2) + Par.g k t := by
  simp only [Sec4_nextSegment, Tree_dHalf_even]

theorem Sec4_rho_add_lambda (k s : ℕ) :
    Par.rho k (s + Par.Lambda k) = Par.w k s := by
  rw [Sec4_rho_pow, Sec4_w_pow, Par.Lambda]
  ring_nf

/-- A half-width of at least `w_s / 2` forces retirement by index `s + Λ` if it is still
present then. -/
theorem Sec4_finishedColumn_age {k s t : ℕ} {d : ℝ}
    (hage : s + Par.Lambda k ≤ t) (hd : Par.w k s / 2 ≤ d) :
    Par.rho k t / 1024 < d := by
  have h := Sec4_rho_index_mono (k := k) hage
  rw [Sec4_rho_add_lambda] at h
  linarith [Sec4_w_pos k s]

theorem Sec4_H_add_k (k s : ℕ) : Par.H k (s + k) = Par.rho k s := by
  rw [Sec4_H_pow, Sec4_rho_pow]
  ring_nf

/-- A gap containing a retired cell of index `s` can be short at index `t` only if
`t < s + k`. -/
theorem Sec4_shortGap_age {k s t : ℕ} {B : ℝ}
    (hcell : Par.rho k s ≤ B) (hshort : B < Par.H k t) :
    t < s + k := by
  by_contra hh
  have h := Sec4_H_index_mono (k := k) (show s + k ≤ t by omega)
  rw [Sec4_H_add_k] at h
  linarith

end TwoThirds
