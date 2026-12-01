import Superexponential.Section2

/-!
# Proposition 1.3 (`p.discrete`)

We may assume that `n` is even: for `n ≥ 1` we use the even aspect ratio `2n`. Properties (a)_1
and (c)_1 for `D = 𝕋²` (the column of level `J` with left edge `0`) show that `refine(𝕋²)` carries
`A = A_1` to `A_{h_min}` up to a null set, with `h_min = (2n)^{-J} ≤ n^{-J}`, at cost at most
`2n + 23J ≤ 23(n + J)`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

/-- The column `[0, 1]` is the whole torus. -/
lemma column_zero_one : column 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, y, hx₀, hx₁, -, -, rfl⟩ := exists_eq_pt z
  exact ⟨x, ⟨hx₀, hx₁.le⟩, rfl⟩

/-- **Proposition 1.3** (`p.discrete`). -/
theorem discrete : Discrete := by
  refine ⟨23, by norm_num, fun n J hn => ?_⟩
  have he : Even (2 * n) := even_two_mul n
  have h2 : 2 ≤ 2 * n := by omega
  have hw : width (2 * n) J J = 1 := width_self (by omega)
  have haw : (0 : ℝ) + width (2 * n) J J ≤ 1 := by rw [hw]; norm_num
  refine ⟨refine (2 * n) J J 0, refine_valid he h2 le_rfl haw, ?_, (2 * n) ^ J, ?_, ?_⟩
  · calc totalCost (refine (2 * n) J J 0)
        ≤ (((2 * n : ℕ) : ℝ) + 23 * J) * width (2 * n) J J := totalCost_refine_le he h2 le_rfl
      _ = 2 * n + 23 * J := by rw [hw]; push_cast; ring
      _ ≤ 23 * (n + J) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
  · push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) J
  · have h := refine_image_stripes (a := 0) he h2 ⟨0, by simp⟩ haw
    rw [hw, zero_add, column_zero_one, inter_univ, inter_univ] at h
    have hmin_eq : hmin (2 * n) J = 1 / (((2 * n) ^ J : ℕ) : ℝ) := by
      simp [hmin]
    rwa [hmin_eq] at h

end Superexponential
