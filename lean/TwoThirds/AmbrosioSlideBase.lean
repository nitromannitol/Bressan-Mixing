import TwoThirds.AmbrosioSlideHam2

/-!
# The slide: action and angle in scaled time coordinates (algebra)

In the scaled coordinates `U = u/a`, `V = v/h` of the rectangle `(0, W) × (0, h)` and `ω = W/a`, the
level of tex 447 is `h · lev`, `lev = min(V, 1 - V, U, ω - U)` (`AmbrosioSlide_lev`,
`AmbrosioSlide_slideLev_eq`), and the time of `slideLocal` is `AmbrosioSlide_sp ω C U V`
(`AmbrosioSlide_phase_eq`). One turn of level `C` takes `2ω + 2 - 8C = slidePer` (`AmbrosioSlide_per_eq`).
Everything is linear in `(ω, C, U, V)`.

* `AmbrosioSlide_sp_cases`: the four sides of the level rectangle.
* `AmbrosioSlide_sp_close`: two points of the same level, closer than the sides of its rectangle,
  have times that differ, modulo a turn, by at most `|ΔU| + |ΔV|`.
* `AmbrosioSlide_pos_phase`: `slidePos c` inverts `slidePhase c` on the level `c` for any
  `0 < c` with `0 < slideTh` and `0 < slideTv` (no hypothesis `3a < W`).
-/

noncomputable section

namespace TwoThirds

/-- The scaled level `min(V, 1 - V, U, ω - U)`. -/
def AmbrosioSlide_lev (ω U V : ℝ) : ℝ := min (min V (1 - V)) (min U (ω - U))

/-- The time of `(U, V)` on the level rectangle `C`, clockwise from the lower right corner. -/
def AmbrosioSlide_sp (ω C U V : ℝ) : ℝ :=
  if C = V then ω - C - U
  else if C = U then ω - 3 * C + V
  else if C = 1 - V then ω + 1 - 5 * C + U
  else 2 * ω + 2 - 7 * C - V

theorem AmbrosioSlide_lev_le (ω U V : ℝ) :
    AmbrosioSlide_lev ω U V ≤ V ∧ AmbrosioSlide_lev ω U V ≤ 1 - V ∧
      AmbrosioSlide_lev ω U V ≤ U ∧ AmbrosioSlide_lev ω U V ≤ ω - U :=
  ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem AmbrosioSlide_lev_cases (ω U V : ℝ) :
    AmbrosioSlide_lev ω U V = V ∨ AmbrosioSlide_lev ω U V = 1 - V ∨ AmbrosioSlide_lev ω U V = U ∨
      AmbrosioSlide_lev ω U V = ω - U := by
  unfold AmbrosioSlide_lev
  rcases min_choice (min V (1 - V)) (min U (ω - U)) with h1 | h1 <;> rw [h1]
  · rcases min_choice V (1 - V) with h2 | h2 <;> rw [h2] <;> simp
  · rcases min_choice U (ω - U) with h2 | h2 <;> rw [h2] <;> simp

theorem AmbrosioSlide_sp_cases {ω C U V : ℝ} (hC : C = AmbrosioSlide_lev ω U V) :
    (C = V ∧ AmbrosioSlide_sp ω C U V = ω - C - U) ∨
      (C = U ∧ AmbrosioSlide_sp ω C U V = ω - 3 * C + V) ∨
      (C = 1 - V ∧ AmbrosioSlide_sp ω C U V = ω + 1 - 5 * C + U) ∨
      (C = ω - U ∧ AmbrosioSlide_sp ω C U V = 2 * ω + 2 - 7 * C - V) := by
  unfold AmbrosioSlide_sp
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))
    rcases AmbrosioSlide_lev_cases ω U V with e | e | e | e <;> rw [← hC] at e
    · exact absurd e h1
    · exact absurd e h3
    · exact absurd e h2
    · exact e

/-- Two points of the same level `C`, closer than the sides of the level rectangle, have times
that differ by at most `2d` modulo a turn `2ω + 2 - 8C`. -/
theorem AmbrosioSlide_sp_close {ω C U V U' V' d : ℝ} (hC : C = AmbrosioSlide_lev ω U V)
    (hC' : C = AmbrosioSlide_lev ω U' V') (hU : |U - U'| ≤ d) (hV : |V - V'| ≤ d)
    (h1 : d < 1 - 2 * C) (h2 : d < ω - 2 * C) :
    ∃ k : ℤ, |AmbrosioSlide_sp ω C U V - AmbrosioSlide_sp ω C U' V' -
      k * (2 * ω + 2 - 8 * C)| ≤ 2 * d := by
  obtain ⟨b1, b2, b3, b4⟩ := AmbrosioSlide_lev_le ω U V
  obtain ⟨b1', b2', b3', b4'⟩ := AmbrosioSlide_lev_le ω U' V'
  rw [← hC] at b1 b2 b3 b4
  rw [← hC'] at b1' b2' b3' b4'
  obtain ⟨u1, u2⟩ := abs_le.1 hU
  obtain ⟨v1, v2⟩ := abs_le.1 hV
  rcases AmbrosioSlide_sp_cases hC with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ <;>
    rcases AmbrosioSlide_sp_cases hC' with ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ <;>
    rw [s, s'] <;>
    first
    | exact ⟨0, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    | exact ⟨1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    | exact ⟨-1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-! ### Back to the units of `slideLocal` -/

section
variable {W h a : ℝ}

theorem AmbrosioSlide_phase_eq (ha : 0 < a) (hh : 0 < h) (c u v : ℝ) :
    slidePhase W h a c u v = AmbrosioSlide_sp (W / a) (c / h) (u / a) (v / h) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  have e1 : c = v ↔ c / h = v / h := (div_left_inj' hh').symm
  have e2 : c = h * u / a ↔ c / h = u / a := by
    rw [eq_div_iff ha', div_eq_div_iff hh' ha']
    constructor <;> intro H <;> linarith
  have e3 : c = h - v ↔ c / h = 1 - v / h := by
    rw [show 1 - v / h = (h - v) / h by field_simp]
    exact (div_left_inj' hh').symm
  unfold slidePhase AmbrosioSlide_sp slideTh slideTv
  by_cases h1 : c = v
  · rw [if_pos h1, if_pos (e1.1 h1)]
    field_simp
  rw [if_neg h1, if_neg (fun H => h1 (e1.2 H))]
  by_cases h2 : c = h * u / a
  · rw [if_pos h2, if_pos (e2.1 h2)]
    field_simp; ring
  rw [if_neg h2, if_neg (fun H => h2 (e2.2 H))]
  by_cases h3 : c = h - v
  · rw [if_pos h3, if_pos (e3.1 h3)]
    field_simp; ring
  rw [if_neg h3, if_neg (fun H => h3 (e3.2 H))]
  field_simp; ring

theorem AmbrosioSlide_per_eq (ha : 0 < a) (hh : 0 < h) (c : ℝ) :
    slidePer W h a c = 2 * (W / a) + 2 - 8 * (c / h) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  unfold slidePer slideTh slideTv
  field_simp; ring

theorem AmbrosioSlide_slideLev_eq (ha : 0 < a) (hh : 0 < h) (u v : ℝ) :
    slideLev W h a u v = h * AmbrosioSlide_lev (W / a) (u / a) (v / h) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  unfold slideLev AmbrosioSlide_lev
  rw [mul_min_of_nonneg _ _ hh.le, mul_min_of_nonneg _ _ hh.le, mul_min_of_nonneg _ _ hh.le]
  congr 2
  · field_simp
  · field_simp
  · field_simp
  · field_simp

/-- `slidePos c` inverts `slidePhase c` on the boundary of `R_c` (no hypothesis `3a < W`). -/
theorem AmbrosioSlide_pos_phase (ha : 0 < a) (hh : 0 < h) {c u v : ℝ} (hc0 : 0 < c)
    (hthp : 0 < slideTh W h a c) (htvp : 0 < slideTv h c)
    (hcv : c ≤ v) (hcv' : c ≤ h - v) (hcu : a * c / h ≤ u) (hcu' : a * c / h ≤ W - u)
    (hc : c = v ∨ c = h - v ∨ a * c / h = u ∨ a * c / h = W - u) :
    0 ≤ slidePhase W h a c u v ∧ slidePhase W h a c u v < slidePer W h a c ∧
      slidePos W h a c (slidePhase W h a c u v) = (u, v) := by
  have hL0 : 0 < a * c / h := by positivity
  have hth : slideTh W h a c * a = W - 2 * (a * c / h) := by
    unfold slideTh; rw [div_mul_cancel₀ _ ha.ne']; ring
  have htv : slideTv h c * h = h - 2 * c := by
    unfold slideTv; rw [div_mul_cancel₀ _ hh.ne']; ring
  have htv0 : 0 ≤ slideTv h c := htvp.le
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

/-- If `0 ≤ s < P` and `s = t + nP`, then `s = fract(t/P) P`. -/
theorem AmbrosioSlide_fract_of {P s t : ℝ} (hP : 0 < P) (hs0 : 0 ≤ s) (hsP : s < P) (n : ℤ)
    (e : s = t + n * P) : s = Int.fract (t / P) * P := by
  have e' : t / P = s / P + ((-n : ℤ) : ℝ) := by
    rw [e]; push_cast; field_simp; ring
  rw [e', Int.fract_add_intCast, Int.fract_eq_self.2 ⟨div_nonneg hs0 hP.le, (div_lt_one hP).2 hsP⟩,
    div_mul_cancel₀ _ hP.ne']

end

end TwoThirds
