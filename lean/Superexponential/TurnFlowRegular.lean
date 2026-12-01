import Superexponential.TurnFlowRegularMeasure

/-!
# The turn flow compresses Lebesgue measure at most nine times

`centeredTurnFlow ℓ ccw t` agrees at every point with one of nine maps, each of which does not
increase the measure of preimages. The nine maps are the identity, and, for each of the four
triangles `{|y₂| < |y₁|, y₁ > 0}` and its three rotations by quarter turns, the two linear maps of
determinant one that move a point of the triangle before and after the corner of the square: with
`ρ = (a, b)` the point rotated back to the first triangle, `τ = ±2t`, and `w = b / a + τ`,
`a • squarePath w` is `(a, b + τ a)` for `|w| ≤ 1`, `((2 - τ) a - b, a)` for `1 ≤ w ≤ 3`, and
`((τ + 2) a + b, -a)` for `-3 ≤ w ≤ -1`. A counterclockwise turn never uses the third map, and a
clockwise turn never uses the second.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnFlowRegular

/-- The linear map `x ↦ (p x₁ + q x₂, r x₁ + s x₂)`. -/
def lin (p q r s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (p * x.1 + q * x.2, r * x.1 + s * x.2)

theorem preserves_lin {p q r s : ℝ} (h : |p * s - q * r| = 1) : Preserves (lin p q r s) :=
  preserves_linear p q r s h

theorem smul_rot (c : ℝ) (x : ℝ × ℝ) : c • rot x = rot (c • x) := by
  simp [rot]

theorem smul_rot_iterate (c : ℝ) (j : ℕ) (x : ℝ × ℝ) : c • rot^[j] x = rot^[j] (c • x) := by
  induction j generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← smul_rot, ih]

theorem rot_iterate_four (x : ℝ × ℝ) : rot^[4] x = x := by
  simp [rot]

/-- In the first triangle, before the corner. -/
theorem smul_squarePath_first {a b τ : ℝ} (ha : 0 < a) (h₁ : -1 ≤ b / a + τ) (h₂ : b / a + τ ≤ 1) :
    a • squarePath (b / a + τ) = lin 1 0 τ 1 (a, b) := by
  rw [squarePath_0 h₁ h₂]
  have : a * (b / a) = b := by field_simp
  ext <;> simp [lin, mul_add, this]; ring

/-- In the first triangle, after the corner at angle `1`. -/
theorem smul_squarePath_second {a b τ : ℝ} (ha : 0 < a) (h₁ : 1 ≤ b / a + τ) (h₂ : b / a + τ ≤ 3) :
    a • squarePath (b / a + τ) = lin (2 - τ) (-1) 1 0 (a, b) := by
  rw [squarePath_1 h₁ h₂]
  have : a * (b / a) = b := by field_simp
  ext <;> simp [lin, mul_sub, mul_add, this]; ring

/-- In the first triangle, after the corner at angle `-1`. -/
theorem smul_squarePath_third {a b τ : ℝ} (ha : 0 < a) (h₁ : -3 ≤ b / a + τ) (h₂ : b / a + τ ≤ -1) :
    a • squarePath (b / a + τ) = lin (τ + 2) 1 (-1) 0 (a, b) := by
  rw [squarePath_m1 h₁ h₂]
  have : a * (b / a) = b := by field_simp
  ext <;> simp [lin, mul_add, this]; ring

theorem squareAngle_right {y₁ y₂ : ℝ} (h1 : |y₂| < |y₁|) (h2 : 0 < y₁) :
    squareAngle (y₁, y₂) = y₂ / supNorm (y₁, y₂) := by
  rw [squareAngle, if_pos h1, if_pos h2]

theorem squareAngle_left {y₁ y₂ : ℝ} (h1 : |y₂| < |y₁|) (h2 : ¬ 0 < y₁) :
    squareAngle (y₁, y₂) = 4 - y₂ / supNorm (y₁, y₂) := by
  rw [squareAngle, if_pos h1, if_neg h2]

theorem squareAngle_top {y₁ y₂ : ℝ} (h1 : ¬ |y₂| < |y₁|) (h2 : 0 < y₂) :
    squareAngle (y₁, y₂) = 2 - y₁ / supNorm (y₁, y₂) := by
  rw [squareAngle, if_neg h1, if_pos h2]

theorem squareAngle_bottom {y₁ y₂ : ℝ} (h1 : ¬ |y₂| < |y₁|) (h2 : ¬ 0 < y₂) :
    squareAngle (y₁, y₂) = 6 + y₁ / supNorm (y₁, y₂) := by
  rw [squareAngle, if_neg h1, if_neg h2]

/-- Every nonzero point is a rotation by `j ≤ 3` quarter turns of a point `(a, b)` of the first
triangle, `|b| ≤ a`, with `supNorm = a` and `squareAngle = 2 j + b / a`. -/
theorem exists_triangle {y : ℝ × ℝ} (hy : y ≠ 0) :
    ∃ j : ℕ, j ≤ 3 ∧ ∃ a b : ℝ, 0 < a ∧ |b| ≤ a ∧ y = rot^[j] (a, b) ∧ supNorm y = a ∧
      squareAngle y = 2 * j + b / a := by
  obtain ⟨y₁, y₂⟩ := y
  by_cases h1 : |y₂| < |y₁|
  · have hy1 : y₁ ≠ 0 := by
      intro h; rw [h, abs_zero] at h1; exact absurd h1 (not_lt.mpr (abs_nonneg _))
    have hsup : supNorm (y₁, y₂) = |y₁| := max_eq_left h1.le
    by_cases h2 : 0 < y₁
    · rw [abs_of_pos h2] at h1 hsup
      refine ⟨0, by norm_num, y₁, y₂, h2, h1.le, by simp, hsup, ?_⟩
      rw [squareAngle_right (by rwa [abs_of_pos h2]) h2, hsup]; simp
    · have h2' : y₁ < 0 := lt_of_le_of_ne (not_lt.mp h2) hy1
      rw [abs_of_neg h2'] at h1 hsup
      refine ⟨2, by norm_num, -y₁, -y₂, by linarith, by rw [abs_neg]; exact h1.le, ?_, hsup, ?_⟩
      · simp [rot]
      · rw [squareAngle_left (by rwa [abs_of_neg h2']) h2, hsup]
        have : -y₁ ≠ 0 := by linarith
        push_cast; field_simp; ring
  · have h1' : |y₁| ≤ |y₂| := not_lt.mp h1
    have hy2 : y₂ ≠ 0 := by
      intro h
      rw [h, abs_zero] at h1'
      have : y₁ = 0 := abs_nonpos_iff.mp h1'
      exact hy (by rw [this, h]; rfl)
    have hsup : supNorm (y₁, y₂) = |y₂| := max_eq_right h1'
    by_cases h2 : 0 < y₂
    · rw [abs_of_pos h2] at h1' hsup
      refine ⟨1, by norm_num, y₂, -y₁, h2, by rw [abs_neg]; exact h1', ?_, hsup, ?_⟩
      · simp [rot]
      · rw [squareAngle_top h1 h2, hsup]
        push_cast; field_simp; ring
    · have h2' : y₂ < 0 := lt_of_le_of_ne (not_lt.mp h2) hy2
      rw [abs_of_neg h2'] at h1' hsup
      refine ⟨3, by norm_num, -y₂, y₁, by linarith, h1', ?_, hsup, ?_⟩
      · simp [rot]
      · rw [squareAngle_bottom h1 h2, hsup]
        have : -y₂ ≠ 0 := by linarith
        push_cast; field_simp; ring

/-- The signed rate `τ = ±2t` of the angle. -/
def tau (ccw : Bool) (t : ℝ) : ℝ := if ccw then 2 * t else -(2 * t)

/-- The linear map of the second piece of a triangle: after the corner at angle `1` for a
counterclockwise turn, and after the corner at angle `-1` for a clockwise turn. -/
def secondMap (ccw : Bool) (τ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  if ccw then lin (2 - τ) (-1) 1 0 else lin (τ + 2) 1 (-1) 0

theorem preserves_secondMap (ccw : Bool) (τ : ℝ) : Preserves (secondMap ccw τ) := by
  cases ccw
  · exact preserves_lin (by norm_num)
  · exact preserves_lin (by norm_num)

/-- The nine maps. -/
def family (ccw : Bool) (τ : ℝ) : Option (Fin 4 × Bool) → ℝ × ℝ → ℝ × ℝ
  | none => id
  | some (j, false) => fun z => rot^[(j : ℕ)] (lin 1 0 τ 1 (rot^[4 - (j : ℕ)] z))
  | some (j, true) => fun z => rot^[(j : ℕ)] (secondMap ccw τ (rot^[4 - (j : ℕ)] z))

theorem preserves_family (ccw : Bool) (τ : ℝ) (i : Option (Fin 4 × Bool)) :
    Preserves (family ccw τ i) := by
  rcases i with _ | ⟨j, c⟩
  · exact preserves_id
  · cases c
    · exact (preserves_rot.iterate _).comp ((preserves_lin (by norm_num)).comp
        (preserves_rot.iterate _))
    · exact (preserves_rot.iterate _).comp ((preserves_secondMap ccw τ).comp
        (preserves_rot.iterate _))

theorem rot_back {j : ℕ} (hj : j ≤ 3) (x : ℝ × ℝ) : rot^[4 - j] (rot^[j] x) = x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), rot_iterate_four]

/-- At every point, the turn flow agrees with one of the nine maps. -/
theorem flow_mem_family (ℓ : ℝ) (ccw : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ) :
    ∃ i, centeredTurnFlow ℓ ccw t y = family ccw (tau ccw t) i y := by
  unfold centeredTurnFlow
  by_cases hs : supNorm y < ℓ / 2
  swap
  · exact ⟨none, by simp [hs, family]⟩
  rw [if_pos hs]
  by_cases hy : y = 0
  · exact ⟨none, by simp [hy, supNorm, family]⟩
  obtain ⟨j, hj, a, b, ha, hb, hyj, hsup, hang⟩ := exists_triangle hy
  have hba : |b / a| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hb
  obtain ⟨hb1, hb2⟩ := abs_le.mp hba
  have hτ : (if ccw then 2 * t else -(2 * t)) = tau ccw t := rfl
  rw [hτ, hsup, hang]
  have hback : rot^[4 - j] y = (a, b) := by rw [hyj]; exact rot_back hj _
  have hjF : j < 4 := by omega
  have key : ∀ w, -3 ≤ w → w ≤ 3 → a • squarePath (2 * j + w) = rot^[j] (a • squarePath w) :=
    fun w h₁ h₂ => by rw [squarePath_two_mul_add j hj h₁ h₂, smul_rot_iterate]
  have e : 2 * (j : ℝ) + b / a + tau ccw t = 2 * j + (b / a + tau ccw t) := by ring
  rw [e]
  have ht0 := ht.1
  have ht1 := ht.2
  cases ccw
  · -- clockwise
    have hτ' : tau false t = -(2 * t) := rfl
    by_cases hw : -1 ≤ b / a + tau false t
    · refine ⟨some (⟨j, hjF⟩, false), ?_⟩
      simp only [family]
      rw [key _ (by linarith) (by linarith), smul_squarePath_first ha hw (by linarith), hback]
    · refine ⟨some (⟨j, hjF⟩, true), ?_⟩
      simp only [family, secondMap]
      rw [key _ (by linarith) (by linarith), smul_squarePath_third ha (by linarith)
        (by linarith), hback]; simp
  · -- counterclockwise
    have hτ' : tau true t = 2 * t := rfl
    by_cases hw : b / a + tau true t ≤ 1
    · refine ⟨some (⟨j, hjF⟩, false), ?_⟩
      simp only [family]
      rw [key _ (by linarith) (by linarith), smul_squarePath_first ha (by linarith) hw, hback]
    · refine ⟨some (⟨j, hjF⟩, true), ?_⟩
      simp only [family, secondMap]
      rw [key _ (by linarith) (by linarith), smul_squarePath_second ha (by linarith)
        (by linarith), hback]; simp

end Superexponential.TurnFlowRegular

namespace Superexponential

open TurnFlowRegular in
/-- The flow of the turn field at a time `t ∈ [0, 1]` compresses Lebesgue measure on the centered
cell by a factor at most nine. -/
theorem centeredTurnFlowRegular : CenteredTurnFlowRegular := by
  intro ℓ ccw _ _ t ht B _
  have hsub : centeredTurnFlow ℓ ccw t ⁻¹' B ∩
      (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2)) ⊆
      ⋃ i : Option (Fin 4 × Bool), family ccw (tau ccw t) i ⁻¹' B := by
    rintro y ⟨hy, -⟩
    obtain ⟨i, hi⟩ := flow_mem_family ℓ ccw ht y
    exact mem_iUnion.mpr ⟨i, by rw [mem_preimage, ← hi]; exact hy⟩
  calc _ ≤ volume (⋃ i : Option (Fin 4 × Bool), family ccw (tau ccw t) i ⁻¹' B) :=
        measure_mono hsub
    _ ≤ ∑ i : Option (Fin 4 × Bool), volume (family ccw (tau ccw t) i ⁻¹' B) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Option (Fin 4 × Bool), volume B :=
        Finset.sum_le_sum fun i _ => preserves_family ccw (tau ccw t) i B
    _ = 9 * volume B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp

end Superexponential
