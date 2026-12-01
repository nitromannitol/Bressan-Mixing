import Superexponential.TurnFlowDefs

/-!
# The arclength parametrization of the boundary of the square, piece by piece

On each interval `[2k - 1, 2k + 1]` the trapezoid wave `edge` is affine, so `squarePath` is affine
there. This gives the quarter turn identity `squarePath (w + 2) = rot (squarePath w)` for
`w ∈ [-3, 7]`, with `rot (u, v) = (-v, u)`.
-/

noncomputable section

open Set

namespace Superexponential.TurnFlowRegular

/-- The counterclockwise quarter turn `(u, v) ↦ (-v, u)`. -/
def rot (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

theorem unitClamp_of_le {x : ℝ} (h : x ≤ -1) : unitClamp x = -1 := by
  unfold unitClamp
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem unitClamp_of_mem {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : unitClamp x = x := by
  unfold unitClamp
  rw [min_eq_right h₂, max_eq_right h₁]

theorem unitClamp_of_ge {x : ℝ} (h : 1 ≤ x) : unitClamp x = 1 := by
  unfold unitClamp
  rw [min_eq_left h, max_eq_right (by linarith)]

theorem edge_Ico₀ {w : ℝ} (h₁ : -5 ≤ w) (h₂ : w ≤ -3) : edge w = -1 := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonpos (by linarith : w ≤ 0),
    abs_of_nonpos (by linarith : w - 8 ≤ 0), unitClamp_of_le (by linarith),
    unitClamp_of_le (by linarith), unitClamp_of_le (by linarith)]
  ring

theorem edge_Ico₁ {w : ℝ} (h₁ : -3 ≤ w) (h₂ : w ≤ -1) : edge w = w + 2 := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonpos (by linarith : w ≤ 0),
    abs_of_nonpos (by linarith : w - 8 ≤ 0), unitClamp_of_le (by linarith),
    unitClamp_of_mem (by linarith) (by linarith), unitClamp_of_le (by linarith)]
  ring

theorem edge_Ico₂ {w : ℝ} (h₁ : -1 ≤ w) (h₂ : w ≤ 1) : edge w = 1 := by
  unfold edge
  have e1 : unitClamp (2 - (w + 8)) = -1 := unitClamp_of_le (by linarith)
  have e3 : unitClamp (2 - -(w - 8)) = -1 := unitClamp_of_le (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonpos (by linarith : w - 8 ≤ 0), e1, e3]
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h, unitClamp_of_ge (x := 2 - w) (by linarith)]; ring
  · rw [abs_of_nonpos h, unitClamp_of_ge (x := 2 - -w) (by linarith)]; ring

theorem edge_Ico₃ {w : ℝ} (h₁ : 1 ≤ w) (h₂ : w ≤ 3) : edge w = 2 - w := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonneg (by linarith : 0 ≤ w),
    abs_of_nonpos (by linarith : w - 8 ≤ 0), unitClamp_of_le (by linarith),
    unitClamp_of_mem (by linarith) (by linarith), unitClamp_of_le (by linarith)]
  ring

theorem edge_Ico₄ {w : ℝ} (h₁ : 3 ≤ w) (h₂ : w ≤ 5) : edge w = -1 := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonneg (by linarith : 0 ≤ w),
    abs_of_nonpos (by linarith : w - 8 ≤ 0), unitClamp_of_le (by linarith),
    unitClamp_of_le (by linarith), unitClamp_of_le (by linarith)]
  ring

theorem edge_Ico₅ {w : ℝ} (h₁ : 5 ≤ w) (h₂ : w ≤ 7) : edge w = w - 6 := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonneg (by linarith : 0 ≤ w),
    abs_of_nonpos (by linarith : w - 8 ≤ 0), unitClamp_of_le (by linarith),
    unitClamp_of_le (by linarith), unitClamp_of_mem (by linarith) (by linarith)]
  ring

theorem edge_Ico₆ {w : ℝ} (h₁ : 7 ≤ w) (h₂ : w ≤ 9) : edge w = 1 := by
  unfold edge
  have e1 : unitClamp (2 - (w + 8)) = -1 := unitClamp_of_le (by linarith)
  have e2 : unitClamp (2 - w) = -1 := unitClamp_of_le (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonneg (by linarith : 0 ≤ w), e1, e2]
  rcases le_total 0 (w - 8) with h | h
  · rw [abs_of_nonneg h, unitClamp_of_ge (x := 2 - (w - 8)) (by linarith)]; ring
  · rw [abs_of_nonpos h, unitClamp_of_ge (x := 2 - -(w - 8)) (by linarith)]; ring

theorem squarePath_m1 {w : ℝ} (h₁ : -3 ≤ w) (h₂ : w ≤ -1) : squarePath w = (w + 2, -1) := by
  unfold squarePath
  rw [edge_Ico₁ h₁ h₂, edge_Ico₀ (by linarith) (by linarith)]

theorem squarePath_0 {w : ℝ} (h₁ : -1 ≤ w) (h₂ : w ≤ 1) : squarePath w = (1, w) := by
  unfold squarePath
  rw [edge_Ico₂ h₁ h₂, edge_Ico₁ (by linarith) (by linarith)]; simp

theorem squarePath_1 {w : ℝ} (h₁ : 1 ≤ w) (h₂ : w ≤ 3) : squarePath w = (2 - w, 1) := by
  unfold squarePath
  rw [edge_Ico₃ h₁ h₂, edge_Ico₂ (by linarith) (by linarith)]

theorem squarePath_2 {w : ℝ} (h₁ : 3 ≤ w) (h₂ : w ≤ 5) : squarePath w = (-1, 4 - w) := by
  unfold squarePath
  rw [edge_Ico₄ h₁ h₂, edge_Ico₃ (by linarith) (by linarith)]; simp; ring

theorem squarePath_3 {w : ℝ} (h₁ : 5 ≤ w) (h₂ : w ≤ 7) : squarePath w = (w - 6, -1) := by
  unfold squarePath
  rw [edge_Ico₅ h₁ h₂, edge_Ico₄ (by linarith) (by linarith)]

theorem squarePath_4 {w : ℝ} (h₁ : 7 ≤ w) (h₂ : w ≤ 9) : squarePath w = (1, w - 8) := by
  unfold squarePath
  rw [edge_Ico₆ h₁ h₂, edge_Ico₅ (by linarith) (by linarith)]
  exact Prod.ext rfl (by simp; ring)

/-- The quarter turn identity `squarePath (w + 2) = rot (squarePath w)`. -/
theorem squarePath_add_two {w : ℝ} (h₁ : -3 ≤ w) (h₂ : w ≤ 7) :
    squarePath (w + 2) = rot (squarePath w) := by
  rcases le_total w (-1) with a | a
  · rw [squarePath_m1 h₁ a, squarePath_0 (by linarith) (by linarith)]; simp [rot]
  rcases le_total w 1 with b | b
  · rw [squarePath_0 a b, squarePath_1 (by linarith) (by linarith)]; simp [rot]
  rcases le_total w 3 with c | c
  · rw [squarePath_1 b c, squarePath_2 (by linarith) (by linarith)]; simp [rot]; ring
  rcases le_total w 5 with d | d
  · rw [squarePath_2 c d, squarePath_3 (by linarith) (by linarith)]; simp [rot]; ring
  · rw [squarePath_3 d h₂, squarePath_4 (by linarith) (by linarith)]; simp [rot]; ring

/-- The `j`-th quarter turn identity, `squarePath (2 j + w) = rot^j (squarePath w)` for
`w ∈ [-3, 3]` and `j ≤ 3`. -/
theorem squarePath_two_mul_add (j : ℕ) (hj : j ≤ 3) {w : ℝ} (h₁ : -3 ≤ w) (h₂ : w ≤ 3) :
    squarePath (2 * j + w) = rot^[j] (squarePath w) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ 3 := by omega
    have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show 2 * ((n + 1 : ℕ) : ℝ) + w = (2 * n + w) + 2 by push_cast; ring,
      squarePath_add_two (by linarith) (by linarith), ih hn, Function.iterate_succ_apply']

end Superexponential.TurnFlowRegular
