import TwoThirds.Statements

/-!
# Lemma 2.4: the slide

The slide `slideLocal W h a cw` of the paper (Appendix A, `.tex` lines 445-449) moves the point
`(u, v)` of the rectangle `(0, W) × (0, h)` along the boundary of the level rectangle `R_c`,
`c = min(v, h - v, hu/a, h(W - u)/a)`. We write it as `slidePos c (σ ± 1 mod P)`, where
`σ = slidePhase c u v` is the time of `(u, v)` on `R_c` and `P` the time of a full turn, and we
show that `slidePos c` and `slidePhase c` are inverse to each other (`slide_pos_phase`,
`slide_pos_props`). Hence the clockwise and the counterclockwise slides are inverse to each other
off the ridge `c = h/2` (`slide_local_inv`), which is a null set.
-/

noncomputable section

namespace TwoThirds

/-! ### The slide in local coordinates -/

/-- The level `c = min(v, h - v, hu/a, h(W - u)/a)` of `(u, v)`. -/
def slideLev (W h a u v : ℝ) : ℝ := min (min v (h - v)) (min (h * u / a) (h * (W - u) / a))

/-- The time spent on a horizontal side of `R_c`. -/
def slideTh (W h a c : ℝ) : ℝ := (W - a * c / h - a * c / h) / a

/-- The time spent on a vertical side of `R_c`. -/
def slideTv (h c : ℝ) : ℝ := (h - c - c) / h

/-- The time of a full turn around `R_c`. -/
def slidePer (W h a c : ℝ) : ℝ := 2 * slideTh W h a c + 2 * slideTv h c

/-- The time of the point `(u, v)` of `R_c`, clockwise from the lower right corner. -/
def slidePhase (W h a c u v : ℝ) : ℝ :=
  if c = v then (W - a * c / h - u) / a
  else if c = h * u / a then slideTh W h a c + (v - c) / h
  else if c = h - v then slideTh W h a c + slideTv h c + (u - a * c / h) / a
  else 2 * slideTh W h a c + slideTv h c + (h - c - v) / h

/-- The point of `R_c` at time `σ`, clockwise from the lower right corner. -/
def slidePos (W h a c σ : ℝ) : ℝ × ℝ :=
  if σ < slideTh W h a c then (W - a * c / h - a * σ, c)
  else if σ < slideTh W h a c + slideTv h c then (a * c / h, c + h * (σ - slideTh W h a c))
  else if σ < 2 * slideTh W h a c + slideTv h c then
    (a * c / h + a * (σ - slideTh W h a c - slideTv h c), h - c)
  else (W - a * c / h, h - c - h * (σ - 2 * slideTh W h a c - slideTv h c))

theorem slideLocal_eq (W h a : ℝ) (cw : Bool) (u v : ℝ) :
    slideLocal W h a cw u v =
      slidePos W h a (slideLev W h a u v)
        (if slidePer W h a (slideLev W h a u v) = 0 then 0 else
          Int.fract ((if cw then slidePhase W h a (slideLev W h a u v) u v + 1
            else slidePhase W h a (slideLev W h a u v) u v - 1) /
              slidePer W h a (slideLev W h a u v)) * slidePer W h a (slideLev W h a u v)) := rfl

theorem slide_lev_cases (W h a u v : ℝ) :
    slideLev W h a u v = v ∨ slideLev W h a u v = h - v ∨ slideLev W h a u v = h * u / a ∨
      slideLev W h a u v = h * (W - u) / a := by
  unfold slideLev
  rcases min_choice (min v (h - v)) (min (h * u / a) (h * (W - u) / a)) with h1 | h1 <;> rw [h1]
  · rcases min_choice v (h - v) with h2 | h2 <;> rw [h2] <;> simp
  · rcases min_choice (h * u / a) (h * (W - u) / a) with h2 | h2 <;> rw [h2] <;> simp

theorem slide_fract {P s : ℝ} (hP : 0 < P) (hs0 : 0 ≤ s) (hsP : s < P) (d : ℝ) :
    Int.fract ((Int.fract ((s + d) / P) * P - d) / P) * P = s := by
  have e : (Int.fract ((s + d) / P) * P - d) / P = s / P - (⌊(s + d) / P⌋ : ℝ) := by
    rw [Int.fract]; field_simp; ring
  have hf : Int.fract (s / P - (⌊(s + d) / P⌋ : ℝ)) = s / P :=
    Int.fract_eq_iff.2 ⟨div_nonneg hs0 hP.le, (div_lt_one hP).2 hsP, -⌊(s + d) / P⌋,
      by push_cast; ring⟩
  rw [e, hf, div_mul_cancel₀ _ hP.ne']

section
variable {W h a : ℝ}

theorem slide_le_div {c u : ℝ} (ha : 0 < a) (hh : 0 < h) : c ≤ h * u / a ↔ a * c / h ≤ u := by
  rw [le_div_iff₀ ha, div_le_iff₀ hh]; constructor <;> intro H <;> linarith

theorem slide_eq_div {c u : ℝ} (ha : 0 < a) (hh : 0 < h) : c = h * u / a ↔ a * c / h = u := by
  rw [eq_div_iff ha.ne', div_eq_iff hh.ne']; constructor <;> intro H <;> linarith

theorem slide_facts (ha : 0 < a) (_hah : a ≤ h) (hW : 3 * a < W) {c : ℝ} (hc0 : 0 < c)
    (hch : 2 * c ≤ h) :
    0 < a * c / h ∧ 2 * (a * c / h) ≤ a ∧ (2 * c < h → 2 * (a * c / h) < a) ∧
      slideTh W h a c * a = W - 2 * (a * c / h) ∧ 2 < slideTh W h a c ∧
      slideTv h c * h = h - 2 * c ∧ 0 ≤ slideTv h c ∧ (2 * c < h → 0 < slideTv h c) := by
  have hh : 0 < h := by linarith
  have hL : a * c / h * h = a * c := div_mul_cancel₀ _ hh.ne'
  have hth : slideTh W h a c * a = W - 2 * (a * c / h) := by
    unfold slideTh; rw [div_mul_cancel₀ _ ha.ne']; ring
  have htv : slideTv h c * h = h - 2 * c := by
    unfold slideTv; rw [div_mul_cancel₀ _ hh.ne']; ring
  have hLa : 2 * (a * c / h) ≤ a :=
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left hch ha.le]) hh
  refine ⟨by positivity, hLa, fun hc => ?_, hth, ?_, htv, ?_, fun hc => ?_⟩
  · exact lt_of_mul_lt_mul_right (by linarith [mul_lt_mul_of_pos_left hc ha]) hh.le
  · by_contra H; linarith [mul_le_mul_of_nonneg_right (not_lt.1 H) ha.le]
  · by_contra H; linarith [mul_neg_of_neg_of_pos (not_le.1 H) hh]
  · exact lt_of_mul_lt_mul_right (by linarith : 0 * h < slideTv h c * h) hh.le

theorem slide_lev_eq (ha : 0 < a) (hh : 0 < h) {c u v : ℝ} (h1 : c ≤ v) (h2 : c ≤ h - v)
    (h3 : a * c / h ≤ u) (h4 : a * c / h ≤ W - u)
    (h5 : c = v ∨ c = h - v ∨ a * c / h = u ∨ a * c / h = W - u) : slideLev W h a u v = c := by
  refine le_antisymm ?_ (le_min (le_min h1 h2) (le_min ((slide_le_div ha hh).2 h3)
    ((slide_le_div ha hh).2 h4)))
  unfold slideLev
  rcases h5 with h5 | h5 | h5 | h5
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans h5.ge
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans h5.ge
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((slide_eq_div ha hh).2 h5).ge
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((slide_eq_div ha hh).2 h5).ge

/-- `slidePos c` inverts `slidePhase c` on the boundary of `R_c`. -/
theorem slide_pos_phase (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < W) {c u v : ℝ} (hc0 : 0 < c)
    (hcv : c ≤ v) (hcv' : c ≤ h - v) (hcu : a * c / h ≤ u) (hcu' : a * c / h ≤ W - u)
    (hc : c = v ∨ c = h - v ∨ a * c / h = u ∨ a * c / h = W - u) :
    0 ≤ slidePhase W h a c u v ∧ slidePhase W h a c u v < slidePer W h a c ∧
      slidePos W h a c (slidePhase W h a c u v) = (u, v) := by
  have hh : 0 < h := by linarith
  obtain ⟨hL0, hLa, -, hth, hth2, htv, htv0, -⟩ :=
    slide_facts (W := W) ha hah hW hc0 (by linarith)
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
    · obtain rfl : q1 = th := le_antisymm qt (not_lt.1 p1)
      obtain rfl : tv = 0 := le_antisymm (by linarith) htv0
      exact Prod.ext (by dsimp only; linear_combination hth - hq1)
        (by dsimp only; linear_combination -1 * htv + h1)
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
    have tv0 : 0 < tv := lt_of_mul_lt_mul_right
      (by have : c ≠ h - c := fun e => h1 (by linarith)
          have : 2 * c < h := lt_of_le_of_ne (by linarith) (fun e => this (by linarith))
          linarith : 0 * h < tv * h) hh.le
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

/-- `slidePos c` maps `[0, P)` into the open rectangle, onto the boundary of `R_c`, and
`slidePhase c` inverts it off the ridge `c = h/2`. -/
theorem slide_pos_props (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < W) {c σ : ℝ} (hc0 : 0 < c)
    (hch : 2 * c ≤ h) (hσ0 : 0 ≤ σ) (hσP : σ < slidePer W h a c) :
    0 < (slidePos W h a c σ).1 ∧ (slidePos W h a c σ).1 < W ∧ 0 < (slidePos W h a c σ).2 ∧
      (slidePos W h a c σ).2 < h ∧
      slideLev W h a (slidePos W h a c σ).1 (slidePos W h a c σ).2 = c ∧
      (2 * c < h → slidePhase W h a c (slidePos W h a c σ).1 (slidePos W h a c σ).2 = σ) := by
  have hh : 0 < h := by linarith
  obtain ⟨hL0, hLa, -, hth, hth2, htv, htv0, -⟩ := slide_facts (W := W) ha hah hW hc0 hch
  unfold slidePer at hσP
  unfold slidePos
  split_ifs with s1 s2 s3
  · refine ⟨by nlinarith, by nlinarith, hc0, by linarith,
      slide_lev_eq ha hh le_rfl (by linarith) (by nlinarith) (by nlinarith) (Or.inl rfl),
      fun _ => ?_⟩
    unfold slidePhase
    rw [if_pos rfl, sub_sub_cancel, mul_div_cancel_left₀ _ ha.ne']
  · refine ⟨hL0, by linarith, by nlinarith, by nlinarith,
      slide_lev_eq ha hh (by nlinarith) (by nlinarith) le_rfl (by linarith)
        (Or.inr (Or.inr (Or.inl rfl))), fun _ => ?_⟩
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
        (Or.inr (Or.inl (by ring))), fun h2c => ?_⟩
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
        (Or.inr (Or.inr (Or.inr (by ring)))), fun h2c => ?_⟩
    unfold slidePhase
    split_ifs with e1 e2 e3
    · exact absurd e1 (by intro e; linarith)
    · exact absurd ((slide_eq_div ha hh).1 e2) (by intro e; linarith)
    · have : h * (σ - 2 * slideTh W h a c - slideTv h c) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e
      · linarith
      · show slideTh W h a c + slideTv h c + slideTh W h a c = σ; linarith
    · rw [sub_sub_cancel, mul_div_cancel_left₀ _ hh.ne']; ring

/-- The clockwise and the counterclockwise slides map the open rectangle `(0, W) × (0, h)` into
itself, preserve the level `c`, and are inverse to each other off the ridge `c = h/2`. -/
theorem slide_local_inv (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < W) (b : Bool) {u v : ℝ}
    (hu0 : 0 < u) (huW : u < W) (hv0 : 0 < v) (hvh : v < h) :
    0 < (slideLocal W h a b u v).1 ∧ (slideLocal W h a b u v).1 < W ∧
      0 < (slideLocal W h a b u v).2 ∧ (slideLocal W h a b u v).2 < h ∧
      slideLev W h a (slideLocal W h a b u v).1 (slideLocal W h a b u v).2 =
        slideLev W h a u v ∧
      (2 * slideLev W h a u v < h →
        slideLocal W h a (!b) (slideLocal W h a b u v).1 (slideLocal W h a b u v).2 = (u, v)) := by
  have hh : 0 < h := by linarith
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
  rw [hc] at hcv hcv' hcu hcu' hc0 hcs
  obtain ⟨hs0, hsP, hpos⟩ := slide_pos_phase ha hah hW hc0 hcv hcv' hcu hcu' hcs
  have hch : 2 * c ≤ h := by linarith
  have hP : 0 < slidePer W h a c := by
    obtain ⟨-, -, -, -, hth2, -, htv0, -⟩ := slide_facts (W := W) ha hah hW hc0 hch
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
  obtain ⟨p1, p2, p3, p4, plev, pph⟩ := slide_pos_props ha hah hW hc0 hch hσ0 hσP
  rw [himg]
  refine ⟨p1, p2, p3, p4, plev.trans hc.symm, fun h2c => ?_⟩
  rw [hc] at h2c
  rw [slideLocal_eq, plev, if_neg hP.ne', hnb, hδ, pph h2c, ← hσ, slide_fract hP hs0 hsP δ]
  exact hpos

end

end TwoThirds
