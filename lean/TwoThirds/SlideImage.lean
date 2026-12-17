import TwoThirds.SlideNull

/-!
# Lemma 2.4: the image of a set under the slide

* `slide_back` is step (ii) of the paper (`.tex` lines 207-212): the preimage `x` of a point `y`
  off the ridge is `y ± (a, 0)`, or `x` and `y ± (a, 0)` both lie within `3a/2` of the same end
  of the rectangle (or beyond it).
* `slide_pull`, `slide_push`: the projection of the plane onto the torus maps null subsets of a
  unit box to null sets, and pulls null sets back to null sets.
* `lemma_2_4` assembles these: off a null set (the ridge, the images under the slide of the null
  parts of the end rectangles, and their translates by `(±a, 0)`), a point is in the image of `X`
  if and only if it is in `slideImage`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

section
variable {W h a : ℝ}

theorem slide_ridge {u v : ℝ} (hv : v ≠ h / 2) : 2 * slideLev W h a u v < h := by
  have h1 : slideLev W h a u v ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : slideLev W h a u v ≤ h - v := (min_le_left _ _).trans (min_le_right _ _)
  rcases lt_or_gt_of_ne hv with e | e <;> linarith

/-- Step (ii): the preimage `slideLocal false u v` of `(u, v)` under the slide, with `d = a` on
the lower half and `d = -a` on the upper half. -/
theorem slide_back (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < W) {u v d : ℝ} (hu0 : 0 < u)
    (huW : u < W) (hv0 : 0 < v) (hvh : v < h) (hv2 : v ≠ h / 2) (hd : d = a ∨ d = -a)
    (hd1 : v < h / 2 → d = a) (hd2 : h / 2 < v → d = -a) :
    slideLocal W h a false u v = (u + d, v) ∨
      ((slideLocal W h a false u v).1 < 3 * a / 2 ∧ u + d < 3 * a / 2) ∨
      (W - 3 * a / 2 < (slideLocal W h a false u v).1 ∧ W - 3 * a / 2 < u + d) := by
  have hh : 0 < h := by linarith
  have h2c := slide_ridge (W := W) (a := a) (u := u) hv2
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
  rw [hc] at hcv hcv' hcu hcu' hc0 hcs h2c
  obtain ⟨hs0, hsP, hpos⟩ := slide_pos_phase ha hah hW hc0 hcv hcv' hcu hcu' hcs
  obtain ⟨hL0, -, hLa, hth, hth2, htv, htv0, -⟩ := slide_facts (W := W) ha hah hW hc0 h2c.le
  have hL := hLa h2c
  have hP : 0 < slidePer W h a c := by unfold slidePer; linarith
  have hP1 : 1 < slidePer W h a c := by unfold slidePer; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, slidePhase W h a c u v = σ := ⟨_, rfl⟩
  rw [hσ] at hs0 hsP hpos
  have hσ' : slideLocal W h a false u v = slidePos W h a c
      (if 1 ≤ σ then σ - 1 else σ - 1 + slidePer W h a c) := by
    rw [slideLocal_eq, hc, if_neg hP.ne', hσ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    split_ifs with h1
    · rw [Int.fract_eq_self.2 ⟨div_nonneg (by linarith) hP.le, (div_lt_one hP).2 (by linarith)⟩,
        div_mul_cancel₀ _ hP.ne']
    · have e : (σ - 1 + slidePer W h a c) / slidePer W h a c =
          (σ - 1) / slidePer W h a c + 1 := by rw [add_div, div_self hP.ne']
      rw [(Int.fract_eq_iff.2 ⟨by rw [← e]; exact div_nonneg (by linarith) hP.le,
        by rw [← e]; exact (div_lt_one hP).2 (by linarith), -1, by push_cast; ring⟩ :
          Int.fract ((σ - 1) / slidePer W h a c) = (σ - 1) / slidePer W h a c + 1), ← e,
        div_mul_cancel₀ _ hP.ne']
  clear hσ hc hcs
  rw [hσ']
  unfold slidePos at hpos ⊢
  unfold slidePer at hsP ⊢
  generalize a * c / h = L at *
  generalize slideTh W h a c = th at *
  generalize slideTv h c = tv at *
  split_ifs at hpos with p1 p2 p3 <;> simp only [Prod.mk.injEq] at hpos <;>
    obtain ⟨rfl, rfl⟩ := hpos
  · obtain rfl := hd1 (by linarith)
    by_cases h1 : 1 ≤ σ
    · left
      rw [if_pos h1, if_pos (show σ - 1 < th by linarith)]
      simp only [Prod.mk.injEq]; exact ⟨by ring, trivial⟩
    · right; right
      rw [if_neg h1]
      have := mul_lt_mul_of_pos_left (not_le.1 h1) ha
      have := mul_nonneg ha.le hs0
      have := mul_nonneg ha.le htv0
      split_ifs <;> dsimp only <;> constructor <;> linarith
  · rw [if_pos (show 1 ≤ σ by linarith)]
    refine Or.inr (Or.inl ⟨?_, by rcases hd with rfl | rfl <;> linarith⟩)
    have := mul_le_mul_of_nonneg_left (not_lt.1 p1) ha.le
    split_ifs <;> dsimp only <;> linarith
  · obtain rfl := hd2 (by linarith)
    rw [if_pos (show 1 ≤ σ by linarith)]
    by_cases h3 : th + tv ≤ σ - 1
    · left
      rw [if_neg (show ¬σ - 1 < th by linarith), if_neg (show ¬σ - 1 < th + tv by linarith),
        if_pos (show σ - 1 < 2 * th + tv by linarith)]
      simp only [Prod.mk.injEq]; exact ⟨by ring, trivial⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · have := mul_le_mul_of_nonneg_left (not_lt.1 p1) ha.le
        split_ifs <;> dsimp only <;> linarith
      · have := mul_lt_mul_of_pos_left (show σ - th - tv < 1 by linarith) ha
        linarith
  · rw [if_pos (show 1 ≤ σ by linarith)]
    refine Or.inr (Or.inr ⟨?_, by rcases hd with rfl | rfl <;> linarith⟩)
    have := mul_le_mul_of_nonneg_left (not_lt.1 p3) ha.le
    have := mul_nonneg ha.le htv0
    split_ifs <;> dsimp only <;> linarith

end

/-! ### The torus -/

theorem slide_rep_sub {x t : ℝ} (h0 : 0 < t - x) (h1 : t - x < 1) :
    rep ((t : UnitAddCircle) - (x : UnitAddCircle)) = t - x := by
  rw [← AddCircle.coe_sub]
  exact AddCircle.equivIco_coe_of_mem ⟨h0.le, by rw [zero_add]; exact h1⟩

theorem slide_mp (α β : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => pt p.1 p.2)
    (volume.restrict (Ioc α (α + 1) ×ˢ Ioc β (β + 1))) volume := by
  have := (AddCircle.measurePreserving_mk 1 α).prod (AddCircle.measurePreserving_mk 1 β)
  rw [Measure.prod_restrict] at this
  exact this

/-- The projection pulls null sets back to null subsets of a unit box. -/
theorem slide_pull {N : Set TwoTorus} (hN : volume N = 0) (α β : ℝ) :
    volume ((fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' N ∩ (Ioc α (α + 1) ×ˢ Ioc β (β + 1))) = 0 := by
  rw [← Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Ioc)]
  exact (slide_mp α β).quasiMeasurePreserving.preimage_null hN

/-- The projection maps null subsets of a unit box to null sets. -/
theorem slide_push {M : Set (ℝ × ℝ)} (hM : volume M = 0) (α β : ℝ)
    (hMs : M ⊆ Ioc α (α + 1) ×ˢ Ioc β (β + 1)) :
    volume ((fun p : ℝ × ℝ => pt p.1 p.2) '' M) = 0 := by
  let Ψ : TwoTorus → ℝ × ℝ := fun z =>
    ((AddCircle.equivIoc 1 α z.1 : ℝ), (AddCircle.equivIoc 1 β z.2 : ℝ))
  have hΨ : Measurable Ψ :=
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 α).measurable).comp
      measurable_fst).prodMk
      ((measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 β).measurable).comp
        measurable_snd)
  have hinv : ∀ p ∈ Ioc α (α + 1) ×ˢ Ioc β (β + 1), Ψ (pt p.1 p.2) = p := fun p hp =>
    Prod.ext (AddCircle.equivIoc_coe_of_mem hp.1) (AddCircle.equivIoc_coe_of_mem hp.2)
  have hmeas : MeasurableSet (Ψ ⁻¹' toMeasurable volume M) :=
    hΨ (measurableSet_toMeasurable _ _)
  refine measure_mono_null (t := Ψ ⁻¹' toMeasurable volume M) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    show Ψ (pt p.1 p.2) ∈ toMeasurable volume M
    rw [hinv p (hMs hp)]
    exact subset_toMeasurable _ _ hp
  · rw [← (slide_mp α β).measure_preimage hmeas.nullMeasurableSet,
      Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine measure_mono_null (fun p hp => ?_) ((measure_toMeasurable M).trans hM)
    have h1 : Ψ (pt p.1 p.2) ∈ toMeasurable volume M := hp.1
    rwa [hinv p hp.2] at h1

/-! ### The extension of `X` -/

section
variable {α β W h a : ℝ} {X : Set TwoTorus} {w v : ℝ}

theorem slideExt_mid (h0 : 0 < w) (hw : w < W) :
    slideExt α β W h a X w v ↔ pt (α + w) (β + v) ∈ X := by
  unfold slideExt
  constructor
  · rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩)
    · exact absurd e (not_le.2 h0)
    · exact absurd e (not_le.2 hw)
    · exact e
  · exact fun e => Or.inr (Or.inr ⟨h0, hw, e⟩)

theorem slideExt_le (hW : 0 < W) (hw : w ≤ 0) :
    slideExt α β W h a X w v ↔ volume (rect α β (3 * a / 2) h \ X) = 0 := by
  unfold slideExt
  constructor
  · rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩)
    · exact e
    · exact absurd (hW.trans_le e) (not_lt.2 hw)
    · exact absurd e (not_lt.2 hw)
  · exact fun e => Or.inl ⟨hw, e⟩

theorem slideExt_ge (hW : 0 < W) (hw : W ≤ w) :
    slideExt α β W h a X w v ↔ volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0 := by
  unfold slideExt
  constructor
  · rintro (⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e, -⟩)
    · exact absurd (hW.trans_le (hw.trans e)) (lt_irrefl 0)
    · exact e
    · exact absurd e (not_lt.2 hw)
  · exact fun e => Or.inr (Or.inl ⟨hw, e⟩)

end

/-- The open rectangle `(α, α + W) × (β, β + h)` of the plane. -/
def slideBox (α β W h : ℝ) : Set (ℝ × ℝ) := Ioo α (α + W) ×ˢ Ioo β (β + h)

/-! ### Lemma 2.4 -/

theorem lemma_2_4 : lemma_2_4_statement := by
  intro α β W h a X ha hah hW hW1 hh1 hE1 hE2
  have hh : 0 < h := by linarith
  have hW0 : 0 < W := by linarith
  have hBbox : slideBox α β W h ⊆ Ioc α (α + 1) ×ˢ Ioc β (β + 1) := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hloc : ∀ p ∈ slideBox α β W h, rep ((pt p.1 p.2).1 - (α : UnitAddCircle)) = p.1 - α ∧
      rep ((pt p.1 p.2).2 - (β : UnitAddCircle)) = p.2 - β := fun p hp =>
    ⟨slide_rep_sub (by linarith [hp.1.1]) (by linarith [hp.1.2]),
      slide_rep_sub (by linarith [hp.2.1]) (by linarith [hp.2.2])⟩
  have hinj : ∀ p ∈ slideBox α β W h, ∀ q ∈ slideBox α β W h, pt p.1 p.2 = pt q.1 q.2 →
      p = q := by
    intro p hp q hq e
    have h1 := hloc p hp
    have h2 := hloc q hq
    rw [e] at h1
    exact Prod.ext (by linarith [h1.1.symm.trans h2.1]) (by linarith [h1.2.symm.trans h2.2])
  have hS : ∀ (b : Bool), ∀ p ∈ slideBox α β W h, Move.map (.slide α β W h a b) (pt p.1 p.2) =
      pt (slideG α β W h a b p).1 (slideG α β W h a b p).2 := by
    intro b p hp
    simp only [Move.map, if_pos (show pt p.1 p.2 ∈ rect α β W h from ⟨p, hp, rfl⟩),
      (hloc p hp).1, (hloc p hp).2]
    rfl
  have hfix : ∀ z, z ∉ rect α β W h → Move.map (.slide α β W h a true) z = z := fun z hz => by
    simp only [Move.map, if_neg hz]
  have hG : ∀ (b : Bool), ∀ p ∈ slideBox α β W h, slideG α β W h a b p ∈ slideBox α β W h ∧
      slideLev W h a ((slideG α β W h a b p).1 - α) ((slideG α β W h a b p).2 - β) =
        slideLev W h a (p.1 - α) (p.2 - β) ∧
      (2 * slideLev W h a (p.1 - α) (p.2 - β) < h →
        slideG α β W h a (!b) (slideG α β W h a b p) = p) := by
    intro b p hp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := slide_local_inv ha hah hW b (u := p.1 - α)
      (v := p.2 - β) (by linarith [hp.1.1]) (by linarith [hp.1.2]) (by linarith [hp.2.1])
      (by linarith [hp.2.2])
    refine ⟨mk_mem_prod ⟨?_, ?_⟩ ⟨?_, ?_⟩, ?_, fun h2 => ?_⟩ <;>
      try simp only [slideG, add_sub_cancel_left]
    · linarith
    · linarith
    · linarith
    · linarith
    · exact i5
    · rw [i6 h2]; exact Prod.ext (by simp) (by simp)
  have hN : ∀ E : Set TwoTorus, (volume (E \ X) = 0 ∨ volume (E ∩ X) = 0) →
      ∃ N, volume N = 0 ∧ ∀ z ∈ E, z ∉ N → (z ∈ X ↔ volume (E \ X) = 0) := by
    intro E hE
    by_cases hP : volume (E \ X) = 0
    · exact ⟨E \ X, hP, fun z hz hzN =>
        ⟨fun _ => hP, fun _ => not_not.1 fun hx => hzN ⟨hz, hx⟩⟩⟩
    · exact ⟨E ∩ X, hE.resolve_left hP, fun z hz hzN =>
        ⟨fun hx => absurd ⟨hz, hx⟩ hzN, fun e => absurd e hP⟩⟩
  obtain ⟨N1, hN1, hX1⟩ := hN _ hE1
  obtain ⟨N2, hN2, hX2⟩ := hN _ hE2
  let pre : Set TwoTorus → Set (ℝ × ℝ) := fun N =>
    (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' N ∩ slideBox α β W h
  let bad : Set TwoTorus → Set (ℝ × ℝ) := fun N => slideG α β W h a true '' pre N ∪
    (fun p : ℝ × ℝ => (p.1 - a, p.2)) '' pre N ∪ (fun p : ℝ × ℝ => (p.1 + a, p.2)) '' pre N
  have hbad : ∀ N : Set TwoTorus, volume N = 0 → volume (bad N) = 0 := by
    intro N hN0
    have h0 : volume (pre N) = 0 :=
      measure_mono_null (inter_subset_inter_right _ hBbox) (slide_pull hN0 α β)
    exact measure_union_null (measure_union_null (slideG_null α β W h a true h0)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
        (by fun_prop) h0))
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
        (by fun_prop) h0)
  let D := {p : ℝ × ℝ | p.2 - β = h / 2} ∪ bad N1 ∪ bad N2
  have hD1 : bad N1 ⊆ D := fun _ h => Or.inl (Or.inr h)
  have hD2 : bad N2 ⊆ D := fun _ h => Or.inr h
  have hD : volume D = 0 := by
    refine measure_union_null (measure_union_null ?_ (hbad N1 hN1)) (hbad N2 hN2)
    refine measure_mono_null (t := univ ×ˢ {β + h / 2})
      (fun p (hp : p.2 - β = h / 2) => ⟨mem_univ _, show p.2 = β + h / 2 by linarith⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hE := slide_push (M := D ∩ slideBox α β W h) (measure_mono_null inter_subset_left hD)
    α β (inter_subset_right.trans hBbox)
  have key : ∀ y, y ∉ (fun p : ℝ × ℝ => pt p.1 p.2) '' (D ∩ slideBox α β W h) →
      (y ∈ Move.map (.slide α β W h a true) '' X ↔ y ∈ slideImage α β W h a X) := by
    intro y hyE
    by_cases hyR : y ∈ rect α β W h
    · obtain ⟨p, hp, e0⟩ := hyR
      have e0' : pt p.1 p.2 = y := e0
      subst e0'
      have hpD : p ∉ D := fun hD => hyE ⟨p, ⟨hD, hp⟩, rfl⟩
      have hv : p.2 - β ≠ h / 2 := fun e => hpD (Or.inl (Or.inl e))
      have hr := slide_ridge (W := W) (a := a) (u := p.1 - α) hv
      have hG1 := (hG false p hp).1
      have hback : slideG α β W h a true (slideG α β W h a false p) = p := (hG false p hp).2.2 hr
      have hnot : ∀ N, bad N ⊆ D → ∀ q ∈ slideBox α β W h, (slideG α β W h a true q = p ∨
          (q.1 - a, q.2) = p ∨ (q.1 + a, q.2) = p) → pt q.1 q.2 ∉ N := by
        intro N hND q hq hqp hqN
        apply hpD; apply hND
        rcases hqp with e | e | e
        · exact Or.inl (Or.inl ⟨q, ⟨hqN, hq⟩, e⟩)
        · exact Or.inl (Or.inr ⟨q, ⟨hqN, hq⟩, e⟩)
        · exact Or.inr ⟨q, ⟨hqN, hq⟩, e⟩
      have himg : pt p.1 p.2 ∈ Move.map (.slide α β W h a true) '' X ↔
          pt (slideG α β W h a false p).1 (slideG α β W h a false p).2 ∈ X := by
        constructor
        · rintro ⟨z, hz, e⟩
          by_cases hzR : z ∈ rect α β W h
          · obtain ⟨q, hq, e2⟩ := hzR
            have e2' : pt q.1 q.2 = z := e2
            subst e2'
            rw [hS true q hq] at e
            have e' := hinj _ (hG true q hq).1 p hp e
            have hlq := (hG true q hq).2.1
            rw [e'] at hlq
            have hq' : slideG α β W h a false p = q := by
              have := (hG true q hq).2.2 (by rw [← hlq]; exact hr)
              rw [e'] at this
              exact this
            rwa [hq']
          · rw [hfix z hzR] at e
            subst e
            exact (hzR ⟨p, hp, rfl⟩).elim
        · exact fun hx => ⟨_, hx, by rw [hS true _ hG1, hback]⟩
      obtain ⟨d, hdd⟩ : ∃ d, (if p.2 - β < h / 2 then a else -a) = d := ⟨_, rfl⟩
      have hY : pt p.1 p.2 ∈ slideImage α β W h a X ↔
          slideExt α β W h a X (p.1 - α + d) (p.2 - β) := by
        simp only [slideImage, mem_setOf_eq, (hloc p hp).1, (hloc p hp).2,
          show pt p.1 p.2 ∈ rect α β W h from ⟨p, hp, rfl⟩, not_true_eq_false, false_and,
          true_and, false_or]
        rcases lt_or_gt_of_ne hv with e | e
        · rw [if_pos e] at hdd; subst hdd
          simp only [e, not_lt.2 e.le, true_and, false_and, or_false, iff_self]
        · rw [if_neg (not_lt.2 e.le)] at hdd; subst hdd
          simp only [e, not_lt.2 e.le, true_and, false_and, false_or]
          rw [sub_eq_add_neg (p.1 - α) a]
      have hd : d = a ∨ d = -a := by rw [← hdd]; split_ifs <;> simp
      have hd1 : p.2 - β < h / 2 → d = a := fun e => by rw [← hdd, if_pos e]
      have hd2 : h / 2 < p.2 - β → d = -a := fun e => by rw [← hdd, if_neg (not_lt.2 e.le)]
      have hu0 : 0 < p.1 - α := by linarith [hp.1.1]
      have huW : p.1 - α < W := by linarith [hp.1.2]
      have hv0 : 0 < p.2 - β := by linarith [hp.2.1]
      have hvh : p.2 - β < h := by linarith [hp.2.2]
      have htr : ∀ N, bad N ⊆ D → 0 < p.1 - α + d → p.1 - α + d < W →
          pt (α + (p.1 - α + d)) (β + (p.2 - β)) ∉ N := by
        intro N hND h0 h1
        refine hnot N hND (α + (p.1 - α + d), β + (p.2 - β))
          (mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) ?_
        rcases hd with rfl | rfl
        · exact Or.inr (Or.inl (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
        · exact Or.inr (Or.inr (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
      obtain ⟨s, hs⟩ : ∃ s, slideLocal W h a false (p.1 - α) (p.2 - β) = s := ⟨_, rfl⟩
      have hx : slideG α β W h a false p = (α + s.1, β + s.2) := by rw [← hs]; rfl
      obtain ⟨j1, j2, j3, j4, -, -⟩ := slide_local_inv ha hah hW false hu0 huW hv0 hvh
      have hsl := slide_back ha hah hW hu0 huW hv0 hvh hv hd hd1 hd2
      rw [hs] at j1 j2 j3 j4 hsl
      rw [hx] at hG1 hback himg
      rw [himg, hY]
      dsimp only
      rcases hsl with rfl | ⟨hB1, hB2⟩ | ⟨hC1, hC2⟩
      · dsimp only at j1 j2 ⊢
        rw [slideExt_mid j1 j2]
      · have hxE : pt (α + s.1) (β + s.2) ∈ rect α β (3 * a / 2) h :=
          ⟨(α + s.1, β + s.2), mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
            rfl⟩
        rw [hX1 _ hxE (hnot N1 hD1 _ hG1 (Or.inl hback))]
        rcases le_or_gt (p.1 - α + d) 0 with hw | hw
        · rw [slideExt_le hW0 hw]
        · rw [slideExt_mid hw (by linarith), hX1 _ ⟨(α + (p.1 - α + d), β + (p.2 - β)),
            mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, rfl⟩
            (htr N1 hD1 hw (by linarith))]
      · have hxE : pt (α + s.1) (β + s.2) ∈ rect (α + W - 3 * a / 2) β (3 * a / 2) h :=
          ⟨(α + s.1, β + s.2), mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
            rfl⟩
        rw [hX2 _ hxE (hnot N2 hD2 _ hG1 (Or.inl hback))]
        rcases le_or_gt W (p.1 - α + d) with hw | hw
        · rw [slideExt_ge hW0 hw]
        · rw [slideExt_mid (by linarith) hw, hX2 _ ⟨(α + (p.1 - α + d), β + (p.2 - β)),
            mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, rfl⟩
            (htr N2 hD2 (by linarith) hw)]
    · simp only [slideImage, mem_setOf_eq, hyR, not_false_eq_true, true_and, false_and,
        or_false]
      constructor
      · rintro ⟨z, hz, e⟩
        by_cases hzR : z ∈ rect α β W h
        · obtain ⟨q, hq, e2⟩ := hzR
          have e2' : pt q.1 q.2 = z := e2
          subst e2'
          rw [hS true q hq] at e
          subst e
          exact (hyR ⟨_, (hG true q hq).1, rfl⟩).elim
        · rw [hfix z hzR] at e
          subst e
          exact hz
      · exact fun hy => ⟨y, hy, hfix y hyR⟩
  have hc : compose [Move.slide α β W h a true] = Move.map (.slide α β W h a true) := rfl
  unfold AgreeOn
  rw [hc]
  refine measure_mono_null (fun y hy => ?_) hE
  by_contra hyE
  rcases mem_symmDiff.1 hy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ((key y hyE).1 h1)
  · exact h2 ((key y hyE).2 h1)

end TwoThirds
