import Superexponential.TurnFlowPath

/-!
# The centered flow of the turn field

Properties of `centeredTurnFlow`, the flow of the turn field in coordinates centered at the center
of the square: `supNorm` is preserved, the flow starts at the identity and at time one is the quarter
turn, it is continuous in time, and for all but countably many times it is differentiable with
velocity given by the field `centeredField`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Superexponential.TurnFlow

theorem supNorm_nonneg (y : ℝ × ℝ) : 0 ≤ supNorm y := le_max_of_le_left (abs_nonneg _)

theorem supNorm_smul (r : ℝ) (p : ℝ × ℝ) : supNorm (r • p) = |r| * supNorm p := by
  unfold supNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg r)]

theorem supNorm_eq_zero {y : ℝ × ℝ} : supNorm y = 0 ↔ y = 0 := by
  unfold supNorm
  constructor
  · intro h
    have h1 : |y.1| ≤ 0 := h ▸ le_max_left _ _
    have h2 : |y.2| ≤ 0 := h ▸ le_max_right _ _
    exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
  · rintro rfl; simp

theorem supNorm_pos {y : ℝ × ℝ} (h : y ≠ 0) : 0 < supNorm y :=
  lt_of_le_of_ne (supNorm_nonneg y) (fun e => h (supNorm_eq_zero.mp e.symm))

theorem abs_fst_le_supNorm (y : ℝ × ℝ) : |y.1| ≤ supNorm y := le_max_left _ _
theorem abs_snd_le_supNorm (y : ℝ × ℝ) : |y.2| ≤ supNorm y := le_max_right _ _

/-- A point `y ≠ 0` is `supNorm y • squarePath (squareAngle y)`, with the angle in `(-1, 7]`. -/
theorem squareAngle_spec {y : ℝ × ℝ} (hy : y ≠ 0) :
    squareAngle y ∈ Ioc (-1 : ℝ) 7 ∧ supNorm y • squarePath (squareAngle y) = y := by
  obtain ⟨y1, y2⟩ := y
  have hne : ¬ (y1 = 0 ∧ y2 = 0) := fun h => hy (by rw [h.1, h.2]; rfl)
  unfold squareAngle
  by_cases h1 : |(y1, y2).2| < |(y1, y2).1|
  · simp only at h1
    have hy1 : y1 ≠ 0 := fun h => by
      rw [h, abs_zero] at h1; exact absurd h1 (not_lt.mpr (abs_nonneg _))
    have hsup : supNorm (y1, y2) = |y1| := max_eq_left h1.le
    rw [if_pos (by simpa using h1)]
    by_cases h2 : 0 < y1
    · rw [if_pos (by simpa using h2), hsup, abs_of_pos h2]
      have hlt : |y2 / y1| < 1 := by
        rw [abs_div, abs_of_pos h2, div_lt_one h2]; rwa [abs_of_pos h2] at h1
      have hm := abs_lt.mp hlt
      refine ⟨⟨by simp only at *; linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      rw [squarePath_Icc_m1_1 ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      ext <;> simp
      field_simp
    · have h2' : y1 < 0 := lt_of_le_of_ne (not_lt.mp h2) hy1
      rw [if_neg (by simpa using h2), hsup, abs_of_neg h2']
      have hlt : |y2 / -y1| < 1 := by
        rw [abs_div, abs_neg, abs_of_neg h2', div_lt_one (by linarith)]
        rwa [abs_of_neg h2'] at h1
      have hm := abs_lt.mp hlt
      refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      rw [squarePath_Icc_3_5 ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      ext <;> simp
      field_simp
  · simp only at h1
    have hle : |y1| ≤ |y2| := not_lt.mp h1
    have hsup : supNorm (y1, y2) = |y2| := max_eq_right hle
    have hy2 : y2 ≠ 0 := fun h => hne ⟨by simpa [h] using hle, h⟩
    rw [if_neg (by simpa using h1)]
    by_cases h2 : 0 < y2
    · rw [if_pos (by simpa using h2), hsup, abs_of_pos h2]
      have hlt : |y1 / y2| ≤ 1 := by
        rw [abs_div, abs_of_pos h2, div_le_one h2]; rwa [abs_of_pos h2] at hle
      have hm := abs_le.mp hlt
      refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      rw [squarePath_Icc_1_3 ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      ext <;> simp
      field_simp
    · have h2' : y2 < 0 := lt_of_le_of_ne (not_lt.mp h2) hy2
      rw [if_neg (by simpa using h2), hsup, abs_of_neg h2']
      have hlt : |y1 / -y2| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_neg h2', div_le_one (by linarith)]
        rwa [abs_of_neg h2'] at hle
      have hm := abs_le.mp hlt
      refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      rw [squarePath_Icc_5_7 ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      ext <;> simp
      field_simp


/-- The time shift of the angle: `+2t` if counterclockwise, `-2t` otherwise. -/
def angleShift (ccw : Bool) (t : ℝ) : ℝ := if ccw then 2 * t else -(2 * t)

/-- The velocity of the flow in centered coordinates, as in `turnField`. -/
def centeredField (ℓ : ℝ) (ccw : Bool) (y : ℝ × ℝ) : ℝ × ℝ :=
  let σ : ℝ := if ccw then 1 else -1
  if supNorm y < ℓ / 2 then
    if |y.2| < |y.1| then (0, σ * (2 * y.1)) else (σ * (-(2 * y.2)), 0)
  else 0

theorem centeredTurnFlow_of_le {ℓ : ℝ} {ccw : Bool} {t : ℝ} {y : ℝ × ℝ} (h : ℓ / 2 ≤ supNorm y) :
    centeredTurnFlow ℓ ccw t y = y := by
  unfold centeredTurnFlow; rw [if_neg (not_lt.mpr h)]

theorem centeredTurnFlow_of_lt {ℓ : ℝ} {ccw : Bool} {t : ℝ} {y : ℝ × ℝ} (h : supNorm y < ℓ / 2) :
    centeredTurnFlow ℓ ccw t y = supNorm y • squarePath (squareAngle y + angleShift ccw t) := by
  unfold centeredTurnFlow; rw [if_pos h]; rfl

theorem angleShift_mem {ccw : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Ioc (-1 : ℝ) 7) : a + angleShift ccw t ∈ Icc (-3 : ℝ) 9 := by
  unfold angleShift
  cases ccw <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
    constructor <;> linarith [ht.1, ht.2, ha.1, ha.2]

theorem centeredTurnFlow_zero (ℓ : ℝ) (ccw : Bool) (y : ℝ × ℝ) :
    centeredTurnFlow ℓ ccw 0 y = y := by
  by_cases h : supNorm y < ℓ / 2
  · rw [centeredTurnFlow_of_lt h]
    by_cases hy : y = 0
    · subst hy; simp [supNorm]
    · have := (squareAngle_spec hy).2
      simpa [angleShift] using this
  · exact centeredTurnFlow_of_le (not_lt.mp h)

theorem supNorm_centeredTurnFlow {ℓ : ℝ} {ccw : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : ℝ × ℝ) : supNorm (centeredTurnFlow ℓ ccw t y) = supNorm y := by
  by_cases h : supNorm y < ℓ / 2
  · rw [centeredTurnFlow_of_lt h]
    by_cases hy : y = 0
    · subst hy; simp [supNorm]
    · rw [supNorm_smul, supNorm_squarePath (angleShift_mem ht (squareAngle_spec hy).1),
        mul_one, abs_of_nonneg (supNorm_nonneg y)]
  · rw [centeredTurnFlow_of_le (not_lt.mp h)]

theorem continuous_centeredTurnFlow (ℓ : ℝ) (ccw : Bool) (y : ℝ × ℝ) :
    Continuous fun t => centeredTurnFlow ℓ ccw t y := by
  by_cases h : supNorm y < ℓ / 2
  · have hc : Continuous fun t : ℝ => angleShift ccw t := by
      unfold angleShift
      cases ccw
      · exact (continuous_const.mul continuous_id).neg
      · exact continuous_const.mul continuous_id
    simp_rw [centeredTurnFlow_of_lt h]
    exact (continuous_squarePath.comp (continuous_const.add hc)).const_smul (supNorm y)
  · simp_rw [centeredTurnFlow_of_le (not_lt.mp h)]
    exact continuous_const

/-- At time one the flow is the quarter turn inside the open square. -/
theorem centeredTurnFlow_one {ℓ : ℝ} (ccw : Bool) {y : ℝ × ℝ} (h : supNorm y < ℓ / 2) :
    centeredTurnFlow ℓ ccw 1 y = if ccw then (-y.2, y.1) else (y.2, -y.1) := by
  rw [centeredTurnFlow_of_lt h]
  by_cases hy : y = 0
  · subst hy; cases ccw <;> exact Prod.ext (by simp [supNorm]) (by simp [supNorm])
  obtain ⟨⟨ha1, ha2⟩, hs⟩ := squareAngle_spec hy
  set a := squareAngle y
  set r := supNorm y
  have e1 : y.1 = r * (squarePath a).1 := by rw [← hs]; simp
  have e2 : y.2 = r * (squarePath a).2 := by rw [← hs]; simp
  cases ccw
  · have := squarePath_add_two (w := a - 2) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at this
    have h1 : (squarePath a).1 = -(squarePath (a - 2)).2 := congrArg Prod.fst this
    have h2 : (squarePath a).2 = (squarePath (a - 2)).1 := congrArg Prod.snd this
    simp only [angleShift, Bool.false_eq_true, if_false]
    rw [show a + -(2 * 1) = a - 2 by ring]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; rw [e2, h2]
    · simp only [Prod.smul_snd, smul_eq_mul]; rw [e1, h1]; ring
  · have := squarePath_add_two (w := a) ⟨by linarith, by linarith⟩
    simp only [angleShift, if_true]
    rw [show a + 2 * 1 = a + 2 by ring, this]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; rw [e2]; ring
    · simp only [Prod.smul_snd, smul_eq_mul]; rw [e1]


/-- The rate `±2` at which the angle moves. -/
def angleRate (ccw : Bool) : ℝ := if ccw then 2 else -2

theorem hasDerivAt_angleShift (ccw : Bool) (a τ : ℝ) :
    HasDerivAt (fun s => a + angleShift ccw s) (angleRate ccw) τ := by
  unfold angleShift angleRate
  cases ccw
  · simpa using ((hasDerivAt_id τ).const_mul 2).neg.const_add a
  · simpa using ((hasDerivAt_id τ).const_mul 2).const_add a

theorem centeredField_smul {ℓ r : ℝ} (ccw : Bool) {p : ℝ × ℝ} (hr : 0 < r) (hrℓ : r < ℓ / 2)
    (hp : supNorm p = 1) :
    centeredField ℓ ccw (r • p) = r • (angleRate ccw • tangent p) := by
  have hs : supNorm (r • p) = r := by rw [supNorm_smul, hp, abs_of_pos hr, mul_one]
  unfold centeredField
  simp only [hs, if_pos hrℓ]
  have key : |(r • p).2| < |(r • p).1| ↔ |p.2| < |p.1| := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr]
    exact mul_lt_mul_iff_right₀ hr
  unfold tangent angleRate
  by_cases h : |p.2| < |p.1|
  · rw [if_pos (key.mpr h), if_pos h]
    cases ccw <;> ext <;> simp <;> ring
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
    cases ccw <;> ext <;> simp <;> ring

/-- Away from countably many times, the centered flow solves the equation of the field. -/
theorem hasDerivAt_centeredTurnFlow {ℓ : ℝ} {ccw : Bool} {y : ℝ × ℝ} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hk : ∀ k : ℤ, squareAngle y + angleShift ccw τ ≠ 2 * k + 1) :
    HasDerivAt (fun s => centeredTurnFlow ℓ ccw s y)
      (centeredField ℓ ccw (centeredTurnFlow ℓ ccw τ y)) τ := by
  by_cases h : supNorm y < ℓ / 2
  · by_cases hy : y = 0
    · subst hy
      have e : ∀ s, centeredTurnFlow ℓ ccw s (0 : ℝ × ℝ) = 0 := fun s => by
        rw [centeredTurnFlow_of_lt h]; simp [supNorm]
      have e0 : centeredField ℓ ccw (0 : ℝ × ℝ) = 0 := by
        unfold centeredField
        rw [if_pos h]
        cases ccw <;> exact Prod.ext (by simp) (by simp)
      simp_rw [e, e0]
      exact hasDerivAt_const τ _
    · obtain ⟨⟨ha1, ha2⟩, hs⟩ := squareAngle_spec hy
      set a := squareAngle y
      have hr : 0 < supNorm y := supNorm_pos hy
      have hw := angleShift_mem (ccw := ccw) (t := τ) ⟨hτ.1.le, hτ.2.le⟩ ⟨ha1, ha2⟩
      have hw' : a + angleShift ccw τ ∈ Ioo (-3 : ℝ) 9 := by
        unfold angleShift
        cases ccw <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
          constructor <;> linarith [hτ.1, hτ.2, ha1, ha2]
      have hd := (hasDerivAt_squarePath hw' hk).scomp τ (hasDerivAt_angleShift ccw a τ)
      have hd2 := hd.const_smul (supNorm y)
      have e : (fun s => centeredTurnFlow ℓ ccw s y) =
          fun s => supNorm y • (squarePath ∘ fun s => a + angleShift ccw s) s := by
        funext s; rw [centeredTurnFlow_of_lt h]; rfl
      rw [e, centeredTurnFlow_of_lt h, centeredField_smul ccw hr h (supNorm_squarePath hw)]
      exact hd2
  · have e : ∀ s, centeredTurnFlow ℓ ccw s y = y := fun s => centeredTurnFlow_of_le (not_lt.mp h)
    have e0 : centeredField ℓ ccw y = 0 := by unfold centeredField; rw [if_neg h]
    simp_rw [e, e0]
    exact hasDerivAt_const τ _

end Superexponential.TurnFlow
