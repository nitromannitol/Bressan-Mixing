import TwoThirds.Slide

/-!
# The slide and its inverse, for every valid slide

`slide_local_inv` (`Slide.lean`) assumes `a ≤ h` and `3a < W`, as Lemma 2.4 does. Here we only assume
that the level `c` of the point lies off the two ridges: `2c < h` and `2ac/h < W`, so that the times
`th` and `tv` spent on the sides of `R_c` are positive. The proofs are those of `Slide.lean`.
-/

noncomputable section

namespace TwoThirds

section
variable {W h a : ℝ}

theorem slide_facts' (ha : 0 < a) (hh : 0 < h) {c : ℝ} (hc0 : 0 < c) (hch : 2 * c < h)
    (hcW : 2 * (a * c / h) < W) :
    0 < a * c / h ∧ slideTh W h a c * a = W - 2 * (a * c / h) ∧ 0 < slideTh W h a c ∧
      slideTv h c * h = h - 2 * c ∧ 0 < slideTv h c := by
  have hth : slideTh W h a c * a = W - 2 * (a * c / h) := by
    unfold slideTh; rw [div_mul_cancel₀ _ ha.ne']; ring
  have htv : slideTv h c * h = h - 2 * c := by
    unfold slideTv; rw [div_mul_cancel₀ _ hh.ne']; ring
  refine ⟨by positivity, hth, ?_, htv, ?_⟩
  · exact lt_of_mul_lt_mul_right (by linarith : 0 * a < slideTh W h a c * a) ha.le
  · exact lt_of_mul_lt_mul_right (by linarith : 0 * h < slideTv h c * h) hh.le

theorem slide_pos_phase' (ha : 0 < a) (hh : 0 < h) {c u v : ℝ} (hc0 : 0 < c) (hch : 2 * c < h)
    (hcW : 2 * (a * c / h) < W) (hcv : c ≤ v) (hcv' : c ≤ h - v) (hcu : a * c / h ≤ u)
    (hcu' : a * c / h ≤ W - u) (hc : c = v ∨ c = h - v ∨ a * c / h = u ∨ a * c / h = W - u) :
    0 ≤ slidePhase W h a c u v ∧ slidePhase W h a c u v < slidePer W h a c ∧
      slidePos W h a c (slidePhase W h a c u v) = (u, v) := by
  obtain ⟨hL0, hth, hth2, htv, htv0⟩ := slide_facts' (W := W) ha hh hc0 hch hcW
  unfold slidePhase slidePer slidePos
  simp only [slide_eq_div ha hh]
  have hq1 : (W - a * c / h - u) / a * a = W - a * c / h - u := div_mul_cancel₀ _ ha.ne'
  have hq2 : (v - c) / h * h = v - c := div_mul_cancel₀ _ hh.ne'
  have hq3 : (u - a * c / h) / a * a = u - a * c / h := div_mul_cancel₀ _ ha.ne'
  have hq4 : (h - c - v) / h * h = h - c - v := div_mul_cancel₀ _ hh.ne'
  generalize (W - a * c / h - u) / a = q1 at *
  generalize (v - c) / h = q2 at *
  generalize (u - a * c / h) / a = q3 at *
  generalize (h - c - v) / h = q4 at *
  generalize a * c / h = L at *
  generalize slideTh W h a c = th at *
  generalize slideTv h c = tv at *
  by_cases h1 : c = v
  · rw [if_pos h1]
    have q0 : 0 ≤ q1 := le_of_mul_le_mul_right (by linarith) ha
    have qt : q1 ≤ th := le_of_mul_le_mul_right (by linarith) ha
    refine ⟨q0, by linarith, ?_⟩
    split_ifs with p1 p2 p3
    · exact Prod.ext (by dsimp only; linear_combination -hq1) h1
    · obtain rfl : q1 = th := le_antisymm qt (not_lt.1 p1)
      exact Prod.ext (by dsimp only; linear_combination hth - hq1)
        (by dsimp only; linear_combination h1)
    · linarith
    · linarith
  rw [if_neg h1]
  by_cases h2 : L = u
  · rw [if_pos h2]
    have q0 : 0 ≤ q2 := le_of_mul_le_mul_right (by linarith) hh
    have qt : q2 ≤ tv := le_of_mul_le_mul_right (by linarith) hh
    refine ⟨by linarith, by linarith, ?_⟩
    split_ifs with p1 p2 p3
    · linarith
    · exact Prod.ext h2 (by dsimp only; linear_combination hq2)
    · obtain rfl : q2 = tv := le_antisymm qt (by linarith)
      exact Prod.ext (by dsimp only; linear_combination h2)
        (by dsimp only; linear_combination hq2 - htv)
    · linarith
  rw [if_neg h2]
  by_cases h3 : c = h - v
  · rw [if_pos h3]
    have q0 : 0 ≤ q3 := le_of_mul_le_mul_right (by linarith) ha
    have qt : q3 ≤ th := le_of_mul_le_mul_right (by linarith) ha
    refine ⟨by linarith, by linarith, ?_⟩
    split_ifs with p1 p2 p3
    · linarith
    · linarith
    · exact Prod.ext (by dsimp only; linear_combination hq3)
        (by dsimp only; linear_combination -1 * h3)
    · obtain rfl : q3 = th := le_antisymm qt (by linarith)
      exact Prod.ext (by dsimp only; linear_combination hq3 - hth)
        (by dsimp only; linear_combination -1 * h3)
  rw [if_neg h3]
  have h4 : L = W - u := by
    rcases hc with e | e | e | e
    · exact absurd e h1
    · exact absurd e h3
    · exact absurd e h2
    · exact e
  have q0 : 0 ≤ q4 := le_of_mul_le_mul_right (by linarith) hh
  have qt : q4 < tv := lt_of_mul_lt_mul_right
    (by have : c < v := lt_of_le_of_ne hcv h1
        linarith : q4 * h < tv * h) hh.le
  refine ⟨by linarith, by linarith, ?_⟩
  split_ifs with p1 p2 p3
  · linarith
  · linarith
  · linarith
  · exact Prod.ext (by dsimp only; linear_combination -1 * h4)
      (by dsimp only; linear_combination -1 * hq4)

theorem slide_pos_props' (ha : 0 < a) (hh : 0 < h) {c σ : ℝ} (hc0 : 0 < c) (hch : 2 * c < h)
    (hcW : 2 * (a * c / h) < W) (hσ0 : 0 ≤ σ) (hσP : σ < slidePer W h a c) :
    0 < (slidePos W h a c σ).1 ∧ (slidePos W h a c σ).1 < W ∧ 0 < (slidePos W h a c σ).2 ∧
      (slidePos W h a c σ).2 < h ∧
      slideLev W h a (slidePos W h a c σ).1 (slidePos W h a c σ).2 = c ∧
      slidePhase W h a c (slidePos W h a c σ).1 (slidePos W h a c σ).2 = σ := by
  obtain ⟨hL0, hth, hth2, htv, htv0⟩ := slide_facts' (W := W) ha hh hc0 hch hcW
  unfold slidePer at hσP
  unfold slidePos
  split_ifs with s1 s2 s3
  · refine ⟨by nlinarith, by nlinarith, hc0, by linarith,
      slide_lev_eq ha hh le_rfl (by linarith) (by nlinarith) (by nlinarith) (Or.inl rfl), ?_⟩
    unfold slidePhase
    rw [if_pos rfl, sub_sub_cancel, mul_div_cancel_left₀ _ ha.ne']
  · refine ⟨hL0, by linarith, by nlinarith, by nlinarith,
      slide_lev_eq ha hh (by nlinarith) (by nlinarith) le_rfl (by linarith)
        (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    unfold slidePhase
    split_ifs with e1 e2
    · have : h * (σ - slideTh W h a c) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e
      · linarith
      · show slideTh W h a c = σ; linarith
    · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']; ring
    all_goals exact absurd ((slide_eq_div ha hh).2 rfl) e2
  · refine ⟨by nlinarith, by nlinarith, by linarith, by linarith,
      slide_lev_eq ha hh (by linarith) (by linarith) (by nlinarith) (by nlinarith)
        (Or.inr (Or.inl (by ring))), ?_⟩
    unfold slidePhase
    split_ifs with e1 e2 e3
    · exact absurd e1 (by intro e; linarith)
    · have e := (slide_eq_div ha hh).1 e2
      have : a * (σ - slideTh W h a c - slideTv h c) = 0 := by linarith
      rcases mul_eq_zero.1 this with e' | e'
      · linarith
      · show slideTh W h a c + slideTv h c = σ; linarith
    · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne']; ring
    · exact absurd (by ring) e3
  · have s4 : σ - 2 * slideTh W h a c - slideTv h c < slideTv h c := by linarith
    have s5 : 0 ≤ σ - 2 * slideTh W h a c - slideTv h c := by linarith
    have m1 : h * (σ - 2 * slideTh W h a c - slideTv h c) < h * slideTv h c :=
      mul_lt_mul_of_pos_left s4 hh
    have m2 : 0 ≤ h * (σ - 2 * slideTh W h a c - slideTv h c) := mul_nonneg hh.le s5
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      slide_lev_eq ha hh (by linarith) (by linarith) (by linarith) (by linarith)
        (Or.inr (Or.inr (Or.inr (by ring)))), ?_⟩
    unfold slidePhase
    split_ifs with e1 e2 e3
    · exact absurd e1 (by intro e; linarith)
    · exact absurd ((slide_eq_div ha hh).1 e2) (by intro e; linarith)
    · have : h * (σ - 2 * slideTh W h a c - slideTv h c) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e
      · linarith
      · show slideTh W h a c + slideTv h c + slideTh W h a c = σ; linarith
    · rw [sub_sub_cancel, mul_div_cancel_left₀ _ hh.ne']; ring

/-- The clockwise and the counterclockwise slides map the open rectangle into itself, preserve the
level `c`, and are inverse to each other where `2c < h` and `2ac/h < W`. -/
theorem slide_local_inv' (ha : 0 < a) (hh : 0 < h) (b : Bool) {u v : ℝ} (hu0 : 0 < u)
    (huW : u < W) (hv0 : 0 < v) (hvh : v < h) (hg1 : 2 * slideLev W h a u v < h)
    (hg2 : 2 * (a * slideLev W h a u v / h) < W) :
    0 < (slideLocal W h a b u v).1 ∧ (slideLocal W h a b u v).1 < W ∧
      0 < (slideLocal W h a b u v).2 ∧ (slideLocal W h a b u v).2 < h ∧
      slideLev W h a (slideLocal W h a b u v).1 (slideLocal W h a b u v).2 =
        slideLev W h a u v ∧
      slideLocal W h a (!b) (slideLocal W h a b u v).1 (slideLocal W h a b u v).2 = (u, v) := by
  have hcv : slideLev W h a u v ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have hcv' : slideLev W h a u v ≤ h - v := (min_le_left _ _).trans (min_le_right _ _)
  have hcu : a * slideLev W h a u v / h ≤ u :=
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hcu' : a * slideLev W h a u v / h ≤ W - u :=
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hc0 : 0 < slideLev W h a u v :=
    lt_min (lt_min hv0 (by linarith))
      (lt_min (div_pos (mul_pos hh hu0) ha) (div_pos (mul_pos hh (by linarith)) ha))
  have hcs : slideLev W h a u v = v ∨ slideLev W h a u v = h - v ∨
      a * slideLev W h a u v / h = u ∨ a * slideLev W h a u v / h = W - u := by
    rcases slide_lev_cases W h a u v with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl ((slide_eq_div ha hh).1 e)))
    · exact Or.inr (Or.inr (Or.inr ((slide_eq_div ha hh).1 e)))
  obtain ⟨c, hc⟩ : ∃ c, slideLev W h a u v = c := ⟨_, rfl⟩
  rw [hc] at hcv hcv' hcu hcu' hc0 hcs hg1 hg2
  obtain ⟨hs0, hsP, hpos⟩ := slide_pos_phase' ha hh hc0 hg1 hg2 hcv hcv' hcu hcu' hcs
  have hP : 0 < slidePer W h a c := by
    obtain ⟨-, -, hth2, -, htv0⟩ := slide_facts' (W := W) ha hh hc0 hg1 hg2
    unfold slidePer; linarith
  have hb : ∀ s : ℝ, (if b then s + 1 else s - 1) = s + (if b then 1 else -1) := by
    intro s; cases b <;> simp; ring
  have hnb : ∀ s : ℝ, (if (!b) then s + 1 else s - 1) = s - (if b then 1 else -1) := by
    intro s; cases b <;> simp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (if b then (1 : ℝ) else -1) = δ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, Int.fract ((slidePhase W h a c u v + δ) / slidePer W h a c) *
      slidePer W h a c = σ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ mul_nonneg (Int.fract_nonneg _) hP.le
  have hσP : σ < slidePer W h a c := hσ ▸ by
    have := Int.fract_lt_one ((slidePhase W h a c u v + δ) / slidePer W h a c)
    nlinarith
  have himg : slideLocal W h a b u v = slidePos W h a c σ := by
    rw [slideLocal_eq, hc, if_neg hP.ne', hb, hδ, hσ]
  obtain ⟨p1, p2, p3, p4, plev, pph⟩ := slide_pos_props' ha hh hc0 hg1 hg2 hσ0 hσP
  rw [himg]
  refine ⟨p1, p2, p3, p4, plev.trans hc.symm, ?_⟩
  rw [slideLocal_eq, plev, if_neg hP.ne', hnb, hδ, pph, ← hσ, slide_fract hP hs0 hsP δ]
  exact hpos

end

end TwoThirds
