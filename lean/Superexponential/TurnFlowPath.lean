import Superexponential.TurnFlowDefs

/-!
# The arclength parametrization of the boundary of the square

Properties of `edge` and `squarePath` used for the flow of the turn field: `edge` is piecewise
affine with breakpoints at the odd integers, `squarePath` is continuous, stays on the boundary of
`[-1, 1]²`, is `8`-periodic, and `squarePath (w + 2)` is the quarter turn of `squarePath w`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Superexponential.TurnFlow

theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem continuous_edge : Continuous edge := by
  unfold edge
  have h (c : ℝ) : Continuous fun w : ℝ => unitClamp (2 - |w + c|) :=
    continuous_unitClamp.comp (continuous_const.sub (continuous_abs.comp (continuous_id.add continuous_const)))
  have h8 := h 8
  have h0 := h 0
  have hm := h (-8)
  simp only [add_zero] at h0
  simp only [sub_eq_add_neg] at *
  fun_prop

theorem continuous_squarePath : Continuous squarePath :=
  continuous_edge.prodMk (continuous_edge.comp (continuous_id.sub continuous_const))

theorem edge_Icc_m5_m3 {w : ℝ} (h : w ∈ Icc (-5 : ℝ) (-3)) : edge w = -1 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : w - 8 ≤ 0)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem edge_Icc_m3_m1 {w : ℝ} (h : w ∈ Icc (-3 : ℝ) (-1)) : edge w = w + 2 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : w - 8 ≤ 0)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem edge_Icc_m1_1 {w : ℝ} (h : w ∈ Icc (-1 : ℝ) 1) : edge w = 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rcases abs_cases w with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), a2, abs_of_nonpos (by linarith : w - 8 ≤ 0)] <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem edge_Icc_1_3 {w : ℝ} (h : w ∈ Icc (1 : ℝ) 3) : edge w = 2 - w := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith : w - 8 ≤ 0)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem edge_Icc_3_5 {w : ℝ} (h : w ∈ Icc (3 : ℝ) 5) : edge w = -1 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith : w - 8 ≤ 0)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem edge_Icc_5_7 {w : ℝ} (h : w ∈ Icc (5 : ℝ) 7) : edge w = w - 6 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith : w - 8 ≤ 0)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem edge_Icc_7_9 {w : ℝ} (h : w ∈ Icc (7 : ℝ) 9) : edge w = 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold edge unitClamp
  rcases abs_cases (w - 8) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ w + 8), abs_of_nonneg (by linarith : (0:ℝ) ≤ w), a3] <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith


/-- The velocity of the arclength parametrization at the point `p` of the boundary of `[-1,1]²`. -/
def tangent (p : ℝ × ℝ) : ℝ × ℝ := if |p.2| < |p.1| then (0, p.1) else (-p.2, 0)

theorem squarePath_Icc_m3_m1 {w : ℝ} (h : w ∈ Icc (-3 : ℝ) (-1)) : squarePath w = (w + 2, -1) := by
  unfold squarePath
  rw [edge_Icc_m3_m1 h, edge_Icc_m5_m3 ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem squarePath_Icc_m1_1 {w : ℝ} (h : w ∈ Icc (-1 : ℝ) 1) : squarePath w = (1, w) := by
  unfold squarePath
  rw [edge_Icc_m1_1 h, edge_Icc_m3_m1 ⟨by linarith [h.1], by linarith [h.2]⟩]
  ext <;> simp

theorem squarePath_Icc_1_3 {w : ℝ} (h : w ∈ Icc (1 : ℝ) 3) : squarePath w = (2 - w, 1) := by
  unfold squarePath
  rw [edge_Icc_1_3 h, edge_Icc_m1_1 ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem squarePath_Icc_3_5 {w : ℝ} (h : w ∈ Icc (3 : ℝ) 5) : squarePath w = (-1, 4 - w) := by
  unfold squarePath
  rw [edge_Icc_3_5 h, edge_Icc_1_3 ⟨by linarith [h.1], by linarith [h.2]⟩]
  ext <;> simp; ring

theorem squarePath_Icc_5_7 {w : ℝ} (h : w ∈ Icc (5 : ℝ) 7) : squarePath w = (w - 6, -1) := by
  unfold squarePath
  rw [edge_Icc_5_7 h, edge_Icc_3_5 ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem squarePath_Icc_7_9 {w : ℝ} (h : w ∈ Icc (7 : ℝ) 9) : squarePath w = (1, w - 8) := by
  unfold squarePath
  rw [edge_Icc_7_9 h, edge_Icc_5_7 ⟨by linarith [h.1], by linarith [h.2]⟩]
  ext <;> simp; ring


theorem supNorm_squarePath {w : ℝ} (h : w ∈ Icc (-3 : ℝ) 9) : supNorm (squarePath w) = 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold supNorm
  rcases le_total w (-1) with a | a
  · rw [squarePath_Icc_m3_m1 ⟨h1, a⟩]
    simp only [abs_neg, abs_one]
    rw [abs_le.mpr ⟨by linarith, by linarith⟩ |>.trans_eq' rfl |> fun h => max_eq_right h]
  · rcases le_total w 1 with b | b
    · rw [squarePath_Icc_m1_1 ⟨a, b⟩]
      simp only [abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rcases le_total w 3 with c | c
      · rw [squarePath_Icc_1_3 ⟨b, c⟩]
        simp only [abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rcases le_total w 5 with d | d
        · rw [squarePath_Icc_3_5 ⟨c, d⟩]
          simp only [abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rcases le_total w 7 with e | e
          · rw [squarePath_Icc_5_7 ⟨d, e⟩]
            simp only [abs_neg, abs_one]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [squarePath_Icc_7_9 ⟨e, h2⟩]
            simp only [abs_one]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- `squarePath (w + 2)` is the quarter turn of `squarePath w`. -/
theorem squarePath_add_two {w : ℝ} (h : w ∈ Icc (-3 : ℝ) 7) :
    squarePath (w + 2) = (-(squarePath w).2, (squarePath w).1) := by
  obtain ⟨h1, h2⟩ := h
  rcases le_total w (-1) with a | a
  · rw [squarePath_Icc_m3_m1 ⟨h1, a⟩, squarePath_Icc_m1_1 ⟨by linarith, by linarith⟩]; simp
  · rcases le_total w 1 with b | b
    · rw [squarePath_Icc_m1_1 ⟨a, b⟩, squarePath_Icc_1_3 ⟨by linarith, by linarith⟩]
      ext <;> simp
    · rcases le_total w 3 with c | c
      · rw [squarePath_Icc_1_3 ⟨b, c⟩, squarePath_Icc_3_5 ⟨by linarith, by linarith⟩]
        ext <;> simp; ring
      · rcases le_total w 5 with d | d
        · rw [squarePath_Icc_3_5 ⟨c, d⟩, squarePath_Icc_5_7 ⟨by linarith, by linarith⟩]
          ext <;> simp; ring
        · rw [squarePath_Icc_5_7 ⟨d, h2⟩, squarePath_Icc_7_9 ⟨by linarith, by linarith⟩]
          ext <;> simp; ring

theorem hasDerivAt_of_eq_on {a b w : ℝ} {f : ℝ → ℝ × ℝ} {d : ℝ × ℝ} (hw : w ∈ Ioo a b)
    (hf : ∀ v ∈ Ioo a b, squarePath v = f v) (hd : HasDerivAt f d w) :
    HasDerivAt squarePath d w := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with v hv using hf v hv

/-- Away from the corners, `squarePath` has velocity `tangent (squarePath w)`. -/
theorem hasDerivAt_squarePath {w : ℝ} (h : w ∈ Ioo (-3 : ℝ) 9) (hk : ∀ k : ℤ, w ≠ 2 * k + 1) :
    HasDerivAt squarePath (tangent (squarePath w)) w := by
  obtain ⟨h1, h2⟩ := h
  have n1 : w ≠ -1 := fun h => hk (-1) (by rw [h]; norm_num)
  have n2 : w ≠ 1 := fun h => hk 0 (by rw [h]; norm_num)
  have n3 : w ≠ 3 := fun h => hk 1 (by rw [h]; norm_num)
  have n4 : w ≠ 5 := fun h => hk 2 (by rw [h]; norm_num)
  have n5 : w ≠ 7 := fun h => hk 3 (by rw [h]; norm_num)
  have idd := hasDerivAt_id w
  rcases lt_or_gt_of_ne n1 with a | a
  · have hw : w ∈ Ioo (-3 : ℝ) (-1) := ⟨h1, a⟩
    have hd := (idd.add_const 2).prodMk (hasDerivAt_const w (-1 : ℝ))
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_m3_m1 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_m3_m1 ⟨h1.le, a.le⟩]
    have : ¬ |(-1 : ℝ)| < |w + 2| := by
      rw [abs_neg, abs_one, not_lt]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_neg this]
    simp
  rcases lt_or_gt_of_ne n2 with b | b
  · have hw : w ∈ Ioo (-1 : ℝ) 1 := ⟨a, b⟩
    have hd := (hasDerivAt_const w (1 : ℝ)).prodMk idd
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_m1_1 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_m1_1 ⟨a.le, b.le⟩]
    have : |w| < |(1 : ℝ)| := by rw [abs_one]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_pos this]
  rcases lt_or_gt_of_ne n3 with c | c
  · have hw : w ∈ Ioo (1 : ℝ) 3 := ⟨b, c⟩
    have hd := ((hasDerivAt_id w).const_sub 2).prodMk (hasDerivAt_const w (1 : ℝ))
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_1_3 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_1_3 ⟨b.le, c.le⟩]
    have : ¬ |(1 : ℝ)| < |2 - w| := by
      rw [abs_one, not_lt]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_neg this]
  rcases lt_or_gt_of_ne n4 with d | d
  · have hw : w ∈ Ioo (3 : ℝ) 5 := ⟨c, d⟩
    have hd := (hasDerivAt_const w (-1 : ℝ)).prodMk ((hasDerivAt_id w).const_sub 4)
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_3_5 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_3_5 ⟨c.le, d.le⟩]
    have : |4 - w| < |(-1 : ℝ)| := by
      rw [abs_neg, abs_one]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_pos this]
  rcases lt_or_gt_of_ne n5 with e | e
  · have hw : w ∈ Ioo (5 : ℝ) 7 := ⟨d, e⟩
    have hd := (idd.sub_const 6).prodMk (hasDerivAt_const w (-1 : ℝ))
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_5_7 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_5_7 ⟨d.le, e.le⟩]
    have : ¬ |(-1 : ℝ)| < |w - 6| := by
      rw [abs_neg, abs_one, not_lt]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_neg this]
    simp
  · have hw : w ∈ Ioo (7 : ℝ) 9 := ⟨e, h2⟩
    have hd := (hasDerivAt_const w (1 : ℝ)).prodMk (idd.sub_const 8)
    have := hasDerivAt_of_eq_on hw (fun v hv => squarePath_Icc_7_9 ⟨hv.1.le, hv.2.le⟩) hd
    convert this using 1
    rw [squarePath_Icc_7_9 ⟨e.le, h2.le⟩]
    have : |w - 8| < |(1 : ℝ)| := by rw [abs_one]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    simp only [tangent]
    rw [if_pos this]

end Superexponential.TurnFlow
