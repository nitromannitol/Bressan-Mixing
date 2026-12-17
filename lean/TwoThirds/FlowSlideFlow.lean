import TwoThirds.SlideJacobian
import TwoThirds.SlideInv

/-!
# Lemma A.1 for the slide: the time-`δ` map in local coordinates (`.tex` lines 445-449)

The flow of the slide field moves each point of the open rectangle `(0, W) × (0, h)` along the
boundary of its level rectangle `R_c`; after time `δ` it is at `slidePos c (σ + δ mod P(c))`
(`FlowSlide_X`, which is `slidePos ∘ slideRot δ ∘ slidePhi` as in `slideLocal_eq_comp`). Off the two
ridges `2c = h` and `2ac/h = W` (the set `FlowSlide_G`, whose complement in the rectangle lies on six
lines), the maps form a group: `X δ' ∘ X δ = X (δ + δ')` (`FlowSlide_X_add`). Each `X δ` is
measurable and compresses area at most twice (`FlowSlide_X_compress`), by `slideAff_image_le` for the
inverse `X (-δ)`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

/-- The open rectangle `(0, W) × (0, h)`. -/
def FlowSlide_box (W h : ℝ) : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 h

/-- The composite `slidePos ∘ slideRot δ ∘ slidePhi`. -/
def FlowSlide_core (W h a δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  slidePos W h a (slideRot W h a δ (slidePhi W h a p)).1 (slideRot W h a δ (slidePhi W h a p)).2

open scoped Classical in
/-- The time-`δ` map of the slide field in local coordinates. -/
def FlowSlide_X (W h a δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ FlowSlide_box W h then FlowSlide_core W h a δ p else p

/-- The points of the rectangle off the two ridges. -/
def FlowSlide_G (W h a : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ FlowSlide_box W h ∧ 2 * slideLev W h a p.1 p.2 < h ∧
    2 * (a * slideLev W h a p.1 p.2 / h) < W}

theorem FlowSlide_core_eq (W h a δ : ℝ) (p : ℝ × ℝ) :
    FlowSlide_core W h a δ p = slidePos W h a (slideLev W h a p.1 p.2)
      (if slidePer W h a (slideLev W h a p.1 p.2) = 0 then 0 else
        Int.fract ((slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2 + δ) /
          slidePer W h a (slideLev W h a p.1 p.2)) * slidePer W h a (slideLev W h a p.1 p.2)) :=
  rfl

theorem FlowSlide_X_out {W h a δ : ℝ} {p : ℝ × ℝ} (hp : p ∉ FlowSlide_box W h) :
    FlowSlide_X W h a δ p = p := by
  rw [FlowSlide_X, if_neg hp]

theorem FlowSlide_fract_add {P : ℝ} (hP : P ≠ 0) (s d d' : ℝ) :
    Int.fract ((Int.fract ((s + d) / P) * P + d') / P) = Int.fract ((s + (d + d')) / P) := by
  have e : (Int.fract ((s + d) / P) * P + d') / P = (s + (d + d')) / P - (⌊(s + d) / P⌋ : ℝ) := by
    rw [Int.fract]; field_simp; ring
  rw [e]
  exact Int.fract_eq_fract.2 ⟨-⌊(s + d) / P⌋, by push_cast; ring⟩

section
variable {W h a : ℝ}

/-- The level of a point of the open rectangle. -/
theorem FlowSlide_lev (ha : 0 < a) (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∈ FlowSlide_box W h) :
    0 < slideLev W h a p.1 p.2 ∧ slideLev W h a p.1 p.2 ≤ p.2 ∧
      slideLev W h a p.1 p.2 ≤ h - p.2 ∧ a * slideLev W h a p.1 p.2 / h ≤ p.1 ∧
      a * slideLev W h a p.1 p.2 / h ≤ W - p.1 ∧
      (slideLev W h a p.1 p.2 = p.2 ∨ slideLev W h a p.1 p.2 = h - p.2 ∨
        a * slideLev W h a p.1 p.2 / h = p.1 ∨ a * slideLev W h a p.1 p.2 / h = W - p.1) := by
  obtain ⟨⟨hu0, huW⟩, hv0, hvh⟩ := hp
  refine ⟨lt_min (lt_min hv0 (by linarith))
      (lt_min (div_pos (mul_pos hh hu0) ha) (div_pos (mul_pos hh (by linarith)) ha)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_left _ _)),
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  rcases slide_lev_cases W h a p.1 p.2 with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl ((slide_eq_div ha hh).1 e)))
  · exact Or.inr (Or.inr (Or.inr ((slide_eq_div ha hh).1 e)))

/-- On `G`, the period is positive and `p` is `slidePos c σ₀` with `0 ≤ σ₀ < P`. -/
theorem FlowSlide_G_phase (ha : 0 < a) (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∈ FlowSlide_G W h a) :
    0 < slidePer W h a (slideLev W h a p.1 p.2) ∧
      0 ≤ slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2 ∧
      slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2 < slidePer W h a (slideLev W h a p.1 p.2) ∧
      slidePos W h a (slideLev W h a p.1 p.2) (slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2)
        = p := by
  obtain ⟨hb, hg1, hg2⟩ := hp
  obtain ⟨hc0, hcv, hcv', hcu, hcu', hcs⟩ := FlowSlide_lev ha hh hb
  obtain ⟨hs0, hsP, hpos⟩ := slide_pos_phase' ha hh hc0 hg1 hg2 hcv hcv' hcu hcu' hcs
  obtain ⟨-, -, hth2, -, htv0⟩ := slide_facts' (W := W) ha hh hc0 hg1 hg2
  exact ⟨by unfold slidePer; linarith, hs0, hsP, hpos⟩

/-- On `G`, `X δ` stays in `G` on the same level, and `X δ' ∘ X δ = X (δ + δ')`. -/
theorem FlowSlide_X_G (ha : 0 < a) (hh : 0 < h) (δ : ℝ) {p : ℝ × ℝ} (hp : p ∈ FlowSlide_G W h a) :
    FlowSlide_X W h a δ p ∈ FlowSlide_G W h a ∧
      slideLev W h a (FlowSlide_X W h a δ p).1 (FlowSlide_X W h a δ p).2 =
        slideLev W h a p.1 p.2 ∧
      ∀ δ', FlowSlide_X W h a δ' (FlowSlide_X W h a δ p) = FlowSlide_X W h a (δ + δ') p := by
  obtain ⟨hP, hs0, hsP, hpos⟩ := FlowSlide_G_phase ha hh hp
  obtain ⟨hb, hg1, hg2⟩ := hp
  have hc0 := (FlowSlide_lev ha hh hb).1
  generalize hc : slideLev W h a p.1 p.2 = c at hP hs0 hsP hpos hg1 hg2 hc0
  generalize hσ0 : slidePhase W h a c p.1 p.2 = σ0 at hs0 hsP hpos
  have hX : ∀ δ, FlowSlide_X W h a δ p =
      slidePos W h a c (Int.fract ((σ0 + δ) / slidePer W h a c) * slidePer W h a c) := by
    intro δ
    rw [FlowSlide_X, if_pos hb, FlowSlide_core_eq, hc, hσ0, if_neg hP.ne']
  have hσ0' : 0 ≤ Int.fract ((σ0 + δ) / slidePer W h a c) * slidePer W h a c :=
    mul_nonneg (Int.fract_nonneg _) hP.le
  have hσP : Int.fract ((σ0 + δ) / slidePer W h a c) * slidePer W h a c < slidePer W h a c := by
    have := Int.fract_lt_one ((σ0 + δ) / slidePer W h a c); nlinarith
  obtain ⟨p1, p2, p3, p4, plev, pph⟩ := slide_pos_props' ha hh hc0 hg1 hg2 hσ0' hσP
  have hb' : FlowSlide_X W h a δ p ∈ FlowSlide_box W h := by
    rw [hX]; exact ⟨⟨p1, p2⟩, p3, p4⟩
  rw [hX] at hb' ⊢
  refine ⟨⟨hb', by rw [plev]; exact hg1, by rw [plev]; exact hg2⟩, plev, fun δ' => ?_⟩
  rw [hX, FlowSlide_X, if_pos hb', FlowSlide_core_eq, plev, if_neg hP.ne', pph,
    FlowSlide_fract_add hP.ne']

/-- On `G`, `X 0` is the identity. -/
theorem FlowSlide_X_zero (ha : 0 < a) (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∈ FlowSlide_G W h a) :
    FlowSlide_X W h a 0 p = p := by
  obtain ⟨hP, hs0, hsP, hpos⟩ := FlowSlide_G_phase ha hh hp
  rw [FlowSlide_X, if_pos hp.1, FlowSlide_core_eq, if_neg hP.ne', add_zero,
    Int.fract_eq_self.2 ⟨div_nonneg hs0 hP.le, (div_lt_one hP).2 hsP⟩, div_mul_cancel₀ _ hP.ne']
  exact hpos

/-- On `G`, `X (-δ)` inverts `X δ`. -/
theorem FlowSlide_X_inv (ha : 0 < a) (hh : 0 < h) (δ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ FlowSlide_G W h a) : FlowSlide_X W h a (-δ) (FlowSlide_X W h a δ p) = p := by
  rw [(FlowSlide_X_G ha hh δ hp).2.2, add_neg_cancel, FlowSlide_X_zero ha hh hp]

theorem FlowSlide_measBox : MeasurableSet (FlowSlide_box W h) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem FlowSlide_contLev : Continuous fun p : ℝ × ℝ => slideLev W h a p.1 p.2 := by
  unfold slideLev; fun_prop

theorem FlowSlide_measG : MeasurableSet (FlowSlide_G W h a) := by
  have hc := (FlowSlide_contLev (W := W) (h := h) (a := a))
  refine FlowSlide_measBox.inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_lt (hc.measurable.const_mul _) measurable_const
  · exact measurableSet_lt ((hc.measurable.const_mul _).div_const _ |>.const_mul _) measurable_const

theorem FlowSlide_measCore (ha : 0 < a) (hh : 0 < h) (δ : ℝ) :
    Measurable (FlowSlide_core W h a δ) := by
  have hPc : Continuous fun q : ℝ × ℝ => slidePer W h a q.1 := by
    simp only [slidePer_eq ha hh]; fun_prop
  have m1 : Measurable (slidePhi W h a) := slideAff_measurable (slidePhi_aff ha hh)
  have m2 : Measurable (slideRot W h a δ) :=
    measurable_fst.prodMk (Measurable.ite (measurableSet_eq_fun hPc.measurable measurable_const)
      measurable_const ((measurable_fract.comp ((measurable_snd.add measurable_const).div
        hPc.measurable)).mul hPc.measurable))
  have m3 : Measurable (fun q : ℝ × ℝ => slidePos W h a q.1 q.2) :=
    slideAff_measurable (slidePos_aff ha hh)
  exact m3.comp (m2.comp m1)

theorem FlowSlide_measX (ha : 0 < a) (hh : 0 < h) (δ : ℝ) : Measurable (FlowSlide_X W h a δ) := by
  unfold FlowSlide_X
  exact Measurable.ite FlowSlide_measBox (FlowSlide_measCore ha hh δ) measurable_id

/-- The composite is `SlideAff 1` where the period is not zero. -/
theorem FlowSlide_aff (ha : 0 < a) (hh : 0 < h) (δ : ℝ) :
    SlideAff 1 {p : ℝ × ℝ | slidePer W h a (slideLev W h a p.1 p.2) ≠ 0}
      (FlowSlide_core W h a δ) := by
  have h1 := slideAff_comp (slideAff_mono (subset_univ _) (slidePhi_aff (W := W) ha hh))
    (slideRot_aff (W := W) ha hh δ)
    (S := {p : ℝ × ℝ | slidePer W h a (slideLev W h a p.1 p.2) ≠ 0}) (fun p hp => hp)
  have h2 := slideAff_comp h1 (slidePos_aff (W := W) ha hh) (mapsTo_univ _ _)
  exact slideAff_det_eq (by field_simp) h2

/-! ### The complement of `G` in the rectangle is null -/

theorem FlowSlide_null2 {α β : ℝ} (hα : α ≠ 0) : volume {p : ℝ × ℝ | α * p.2 = β} = 0 := by
  have : {p : ℝ × ℝ | α * p.2 = β} = univ ×ˢ {β / α} := by
    ext p
    simp only [mem_setOf_eq, mem_prod, mem_univ, true_and, mem_singleton_iff]
    rw [eq_div_iff hα, mul_comm]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem FlowSlide_null1 {α β : ℝ} (hα : α ≠ 0) : volume {p : ℝ × ℝ | α * p.1 = β} = 0 := by
  have : {p : ℝ × ℝ | α * p.1 = β} = {β / α} ×ˢ univ := by
    ext p
    simp only [mem_setOf_eq, mem_prod, mem_univ, and_true, mem_singleton_iff]
    rw [eq_div_iff hα, mul_comm]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem FlowSlide_G_null (ha : 0 < a) (hh : 0 < h) :
    volume (FlowSlide_box W h \ FlowSlide_G W h a) = 0 := by
  refine measure_mono_null (t := {p : ℝ × ℝ | 2 * p.2 = h} ∪ {p | (2 * a) * p.2 = h * W} ∪
      {p | (2 * a) * p.2 = 2 * a * h - h * W} ∪ {p | (2 * h) * p.1 = h * a} ∪
      {p | (2 * h) * p.1 = 2 * h * W - h * a} ∪ {p | 2 * p.1 = W}) ?_
    (measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (FlowSlide_null2 two_ne_zero) (FlowSlide_null2 (by positivity)))
      (FlowSlide_null2 (by positivity))) (FlowSlide_null1 (by positivity)))
      (FlowSlide_null1 (by positivity))) (FlowSlide_null1 two_ne_zero))
  rintro p ⟨hb, hG⟩
  obtain ⟨hc0, hcv, hcv', hcu, hcu', hcs⟩ := FlowSlide_lev ha hh hb
  have h2 : 2 * slideLev W h a p.1 p.2 = h ∨ 2 * (a * slideLev W h a p.1 p.2 / h) = W := by
    by_contra H
    push_neg at H
    exact hG ⟨hb, lt_of_le_of_ne (by linarith) H.1, lt_of_le_of_ne (by linarith) H.2⟩
  generalize slideLev W h a p.1 p.2 = c at hc0 hcv hcv' hcu hcu' hcs h2
  have hL : a * c / h * h = a * c := div_mul_cancel₀ _ hh.ne'
  simp only [mem_union, mem_setOf_eq]
  rcases h2 with e | e <;> rcases hcs with f | f | f | f
  · left; left; left; left; left; linarith
  · left; left; left; left; left; linarith
  · left; left; right; linear_combination (-2 * h) * f + a * e + 2 * hL
  · left; right; linear_combination (2 * h) * f - a * e - 2 * hL
  · left; left; left; left; right; linear_combination (-2 * a) * f + h * e - 2 * hL
  · left; left; left; right; linear_combination (2 * a) * f - h * e + 2 * hL
  · right; linarith
  · right; linarith

/-! ### Compression -/

/-- `X δ` compresses area at most twice. -/
theorem FlowSlide_X_compress (ha : 0 < a) (hh : 0 < h) (δ : ℝ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : volume (FlowSlide_X W h a δ ⁻¹' B) ≤ 2 * volume B := by
  have hsub : FlowSlide_X W h a δ ⁻¹' B ⊆
      FlowSlide_core W h a (-δ) '' (B ∩ FlowSlide_G W h a) ∪ B ∪
        (FlowSlide_box W h \ FlowSlide_G W h a) := by
    intro p hp
    by_cases hb : p ∈ FlowSlide_box W h
    · by_cases hg : p ∈ FlowSlide_G W h a
      · left; left
        have hq := (FlowSlide_X_G ha hh δ hg).1
        refine ⟨FlowSlide_X W h a δ p, ⟨hp, hq⟩, ?_⟩
        have := FlowSlide_X_inv ha hh δ hg
        rw [FlowSlide_X, if_pos hq.1] at this
        exact this
      · right; exact ⟨hb, hg⟩
    · left; right
      have : FlowSlide_X W h a δ p = p := FlowSlide_X_out hb
      rw [mem_preimage, this] at hp; exact hp
  have hS : B ∩ FlowSlide_G W h a ⊆ {p : ℝ × ℝ | slidePer W h a (slideLev W h a p.1 p.2) ≠ 0} :=
    fun p hp => (FlowSlide_G_phase ha hh hp.2).1.ne'
  have him := slideAff_image_le (FlowSlide_aff (W := W) ha hh (-δ)) (hB.inter FlowSlide_measG) hS
  rw [abs_one, ENNReal.ofReal_one, one_mul] at him
  calc volume (FlowSlide_X W h a δ ⁻¹' B)
      ≤ volume (FlowSlide_core W h a (-δ) '' (B ∩ FlowSlide_G W h a)) + volume B +
          volume (FlowSlide_box W h \ FlowSlide_G W h a) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ volume B + volume B + 0 := by
        rw [FlowSlide_G_null ha hh]
        exact add_le_add (add_le_add (him.trans (measure_mono inter_subset_left)) le_rfl) le_rfl
    _ = 2 * volume B := by rw [add_zero, two_mul]

end

end TwoThirds
