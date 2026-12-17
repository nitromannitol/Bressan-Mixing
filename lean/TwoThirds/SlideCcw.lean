import TwoThirds.SlideImage

/-!
# Lemma 2.4 for the counterclockwise slide

`slideImageS α β W h a s X` reads the extension of `X` at `u + s` on the lower half of the
rectangle and at `u - s` on its upper half; `slideImageS … a = slideImage` (Lemma 2.4), and
`lemma_2_4_ccw` shows that the counterclockwise slide `cw = false` carries `X` to
`slideImageS … (-a)`. The proof is that of `lemma_2_4` with the roles of the two slides exchanged;
`slide_fwd` is the analogue of `slide_back` for the clockwise slide.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

/-- The set of Lemma 2.4 read at `u + s` on the lower half and at `u - s` on the upper half. -/
def slideImageS (α β W h a s : ℝ) (X : Set TwoTorus) : Set TwoTorus :=
  {z | (z ∉ rect α β W h ∧ z ∈ X) ∨
    (z ∈ rect α β W h ∧ rep (z.2 - (β : UnitAddCircle)) < h / 2 ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) + s) (rep (z.2 - (β : UnitAddCircle)))) ∨
    (z ∈ rect α β W h ∧ h / 2 < rep (z.2 - (β : UnitAddCircle)) ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) - s) (rep (z.2 - (β : UnitAddCircle))))}

theorem slideImageS_cw (α β W h a : ℝ) (X : Set TwoTorus) :
    slideImageS α β W h a a X = slideImage α β W h a X := rfl

section
variable {W h a : ℝ}

/-- The clockwise slide of `(u, v)`: it is `(u - d, v)`, with `d = a` on the lower half and
`d = -a` on the upper half, or it and `u - d` both lie within `3a/2` of the same end. -/
theorem slide_fwd (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < W) {u v d : ℝ} (hu0 : 0 < u)
    (huW : u < W) (hv0 : 0 < v) (hvh : v < h) (hv2 : v ≠ h / 2) (hd : d = a ∨ d = -a)
    (hd1 : v < h / 2 → d = a) (hd2 : h / 2 < v → d = -a) :
    slideLocal W h a true u v = (u - d, v) ∨
      ((slideLocal W h a true u v).1 < 3 * a / 2 ∧ u - d < 3 * a / 2) ∨
      (W - 3 * a / 2 < (slideLocal W h a true u v).1 ∧ W - 3 * a / 2 < u - d) := by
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
  have hσ' : slideLocal W h a true u v = slidePos W h a c
      (if σ + 1 < slidePer W h a c then σ + 1 else σ + 1 - slidePer W h a c) := by
    rw [slideLocal_eq, hc, if_neg hP.ne', hσ]
    simp only [↓reduceIte]
    congr 1
    split_ifs with h1
    · rw [Int.fract_eq_self.2 ⟨div_nonneg (by linarith) hP.le, (div_lt_one hP).2 h1⟩,
        div_mul_cancel₀ _ hP.ne']
    · have hfr : Int.fract ((σ + 1) / slidePer W h a c) =
          (σ + 1 - slidePer W h a c) / slidePer W h a c := by
        rw [Int.fract_eq_iff]
        refine ⟨div_nonneg (by linarith) hP.le, (div_lt_one hP).2 (by linarith), 1, ?_⟩
        push_cast
        rw [← sub_div, div_eq_one_iff_eq hP.ne']
        ring
      rw [hfr, div_mul_cancel₀ _ hP.ne']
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
    rw [if_pos (show σ + 1 < 2 * th + 2 * tv by linarith)]
    by_cases h1 : σ + 1 < th
    · left
      rw [if_pos h1]
      simp only [Prod.mk.injEq]; exact ⟨by ring, trivial⟩
    · right; left
      have e1 := mul_le_mul_of_nonneg_left (not_lt.1 h1) ha.le
      have e2 := mul_lt_mul_of_pos_left (show σ + 1 - th - tv < 1 by linarith) ha
      rw [if_neg h1]
      split_ifs <;> dsimp only <;> constructor <;> linarith
  · rw [if_pos (show σ + 1 < 2 * th + 2 * tv by linarith)]
    refine Or.inr (Or.inl ⟨?_, by rcases hd with rfl | rfl <;> linarith⟩)
    have := mul_lt_mul_of_pos_left (show σ + 1 - th - tv < 1 by linarith) ha
    split_ifs <;> dsimp only <;> linarith
  · obtain rfl := hd2 (by linarith)
    by_cases h3 : σ + 1 < 2 * th + tv
    · left
      rw [if_pos (show σ + 1 < 2 * th + 2 * tv by linarith),
        if_neg (not_lt.2 (show th ≤ σ + 1 by linarith)),
        if_neg (not_lt.2 (show th + tv ≤ σ + 1 by linarith)), if_pos h3]
      simp only [Prod.mk.injEq]; exact ⟨by ring, trivial⟩
    · right; right
      have e1 := mul_le_mul_of_nonneg_left (show th ≤ σ + 1 - th - tv by linarith) ha.le
      have e2 := mul_lt_mul_of_pos_left (show σ + 1 - (2 * th + 2 * tv) < 1 by linarith) ha
      split_ifs <;> dsimp only <;> constructor <;> linarith
  · refine Or.inr (Or.inr ⟨?_, by rcases hd with rfl | rfl <;> linarith⟩)
    have := mul_lt_mul_of_pos_left (show σ + 1 - (2 * th + 2 * tv) < 1 by linarith) ha
    split_ifs <;> dsimp only <;> linarith

end

/-- Lemma 2.4 for the counterclockwise slide: with the hypotheses of `lemma_2_4_statement`, the
slide with `cw = false` carries `X` to `slideImageS … (-a) X`, which reads the extension of `X` at
`u - a` on the lower half and at `u + a` on the upper half. -/
theorem lemma_2_4_ccw (α β W h a : ℝ) (X : Set TwoTorus) (ha : 0 < a) (hah : a ≤ h)
    (hW : 3 * a < W) (hW1 : W ≤ 1) (hh1 : h ≤ 1)
    (hE1 : volume (rect α β (3 * a / 2) h \ X) = 0 ∨ volume (rect α β (3 * a / 2) h ∩ X) = 0)
    (hE2 : volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0 ∨
      volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h ∩ X) = 0) :
    AgreeOn (compose [Move.slide α β W h a false] '' X) (slideImageS α β W h a (-a) X) univ := by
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
  have hfix : ∀ z, z ∉ rect α β W h → Move.map (.slide α β W h a false) z = z := fun z hz => by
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
  let bad : Set TwoTorus → Set (ℝ × ℝ) := fun N => slideG α β W h a false '' pre N ∪
    (fun p : ℝ × ℝ => (p.1 - a, p.2)) '' pre N ∪ (fun p : ℝ × ℝ => (p.1 + a, p.2)) '' pre N
  have hbad : ∀ N : Set TwoTorus, volume N = 0 → volume (bad N) = 0 := by
    intro N hN0
    have h0 : volume (pre N) = 0 :=
      measure_mono_null (inter_subset_inter_right _ hBbox) (slide_pull hN0 α β)
    exact measure_union_null (measure_union_null (slideG_null α β W h a false h0)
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
      (y ∈ Move.map (.slide α β W h a false) '' X ↔ y ∈ slideImageS α β W h a (-a) X) := by
    intro y hyE
    by_cases hyR : y ∈ rect α β W h
    · obtain ⟨p, hp, e0⟩ := hyR
      have e0' : pt p.1 p.2 = y := e0
      subst e0'
      have hpD : p ∉ D := fun hD => hyE ⟨p, ⟨hD, hp⟩, rfl⟩
      have hv : p.2 - β ≠ h / 2 := fun e => hpD (Or.inl (Or.inl e))
      have hr := slide_ridge (W := W) (a := a) (u := p.1 - α) hv
      have hG1 := (hG true p hp).1
      have hback : slideG α β W h a false (slideG α β W h a true p) = p := (hG true p hp).2.2 hr
      have hnot : ∀ N, bad N ⊆ D → ∀ q ∈ slideBox α β W h, (slideG α β W h a false q = p ∨
          (q.1 - a, q.2) = p ∨ (q.1 + a, q.2) = p) → pt q.1 q.2 ∉ N := by
        intro N hND q hq hqp hqN
        apply hpD; apply hND
        rcases hqp with e | e | e
        · exact Or.inl (Or.inl ⟨q, ⟨hqN, hq⟩, e⟩)
        · exact Or.inl (Or.inr ⟨q, ⟨hqN, hq⟩, e⟩)
        · exact Or.inr ⟨q, ⟨hqN, hq⟩, e⟩
      have himg : pt p.1 p.2 ∈ Move.map (.slide α β W h a false) '' X ↔
          pt (slideG α β W h a true p).1 (slideG α β W h a true p).2 ∈ X := by
        constructor
        · rintro ⟨z, hz, e⟩
          by_cases hzR : z ∈ rect α β W h
          · obtain ⟨q, hq, e2⟩ := hzR
            have e2' : pt q.1 q.2 = z := e2
            subst e2'
            rw [hS false q hq] at e
            have e' := hinj _ (hG false q hq).1 p hp e
            have hlq := (hG false q hq).2.1
            rw [e'] at hlq
            have hq' : slideG α β W h a true p = q := by
              have := (hG false q hq).2.2 (by rw [← hlq]; exact hr)
              rw [e'] at this
              exact this
            rwa [hq']
          · rw [hfix z hzR] at e
            subst e
            exact (hzR ⟨p, hp, rfl⟩).elim
        · exact fun hx => ⟨_, hx, by rw [hS false _ hG1, hback]⟩
      obtain ⟨d, hdd⟩ : ∃ d, (if p.2 - β < h / 2 then a else -a) = d := ⟨_, rfl⟩
      have hY : pt p.1 p.2 ∈ slideImageS α β W h a (-a) X ↔
          slideExt α β W h a X (p.1 - α - d) (p.2 - β) := by
        simp only [slideImageS, mem_setOf_eq, (hloc p hp).1, (hloc p hp).2,
          show pt p.1 p.2 ∈ rect α β W h from ⟨p, hp, rfl⟩, not_true_eq_false, false_and,
          true_and, false_or]
        rcases lt_or_gt_of_ne hv with e | e
        · rw [if_pos e] at hdd; subst hdd
          simp only [e, not_lt.2 e.le, true_and, false_and, or_false]
          rw [sub_eq_add_neg (p.1 - α) a]
        · rw [if_neg (not_lt.2 e.le)] at hdd; subst hdd
          simp only [e, not_lt.2 e.le, true_and, false_and, false_or, iff_self]
      have hd : d = a ∨ d = -a := by rw [← hdd]; split_ifs <;> simp
      have hd1 : p.2 - β < h / 2 → d = a := fun e => by rw [← hdd, if_pos e]
      have hd2 : h / 2 < p.2 - β → d = -a := fun e => by rw [← hdd, if_neg (not_lt.2 e.le)]
      have hu0 : 0 < p.1 - α := by linarith [hp.1.1]
      have huW : p.1 - α < W := by linarith [hp.1.2]
      have hv0 : 0 < p.2 - β := by linarith [hp.2.1]
      have hvh : p.2 - β < h := by linarith [hp.2.2]
      have htr : ∀ N, bad N ⊆ D → 0 < p.1 - α - d → p.1 - α - d < W →
          pt (α + (p.1 - α - d)) (β + (p.2 - β)) ∉ N := by
        intro N hND h0 h1
        refine hnot N hND (α + (p.1 - α - d), β + (p.2 - β))
          (mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) ?_
        rcases hd with rfl | rfl
        · exact Or.inr (Or.inr (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
        · exact Or.inr (Or.inl (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
      obtain ⟨s, hs⟩ : ∃ s, slideLocal W h a true (p.1 - α) (p.2 - β) = s := ⟨_, rfl⟩
      have hx : slideG α β W h a true p = (α + s.1, β + s.2) := by rw [← hs]; rfl
      obtain ⟨j1, j2, j3, j4, -, -⟩ := slide_local_inv ha hah hW true hu0 huW hv0 hvh
      have hsl := slide_fwd ha hah hW hu0 huW hv0 hvh hv hd hd1 hd2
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
        rcases le_or_gt (p.1 - α - d) 0 with hw | hw
        · rw [slideExt_le hW0 hw]
        · rw [slideExt_mid hw (by linarith), hX1 _ ⟨(α + (p.1 - α - d), β + (p.2 - β)),
            mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, rfl⟩
            (htr N1 hD1 hw (by linarith))]
      · have hxE : pt (α + s.1) (β + s.2) ∈ rect (α + W - 3 * a / 2) β (3 * a / 2) h :=
          ⟨(α + s.1, β + s.2), mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
            rfl⟩
        rw [hX2 _ hxE (hnot N2 hD2 _ hG1 (Or.inl hback))]
        rcases le_or_gt W (p.1 - α - d) with hw | hw
        · rw [slideExt_ge hW0 hw]
        · rw [slideExt_mid (by linarith) hw, hX2 _ ⟨(α + (p.1 - α - d), β + (p.2 - β)),
            mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, rfl⟩
            (htr N2 hD2 (by linarith) hw)]
    · simp only [slideImageS, mem_setOf_eq, hyR, not_false_eq_true, true_and, false_and,
        or_false]
      constructor
      · rintro ⟨z, hz, e⟩
        by_cases hzR : z ∈ rect α β W h
        · obtain ⟨q, hq, e2⟩ := hzR
          have e2' : pt q.1 q.2 = z := e2
          subst e2'
          rw [hS false q hq] at e
          subst e
          exact (hyR ⟨_, (hG false q hq).1, rfl⟩).elim
        · rw [hfix z hzR] at e
          subst e
          exact hz
      · exact fun hy => ⟨y, hy, hfix y hyR⟩
  have hc : compose [Move.slide α β W h a false] = Move.map (.slide α β W h a false) := rfl
  unfold AgreeOn
  rw [hc]
  refine measure_mono_null (fun y hy => ?_) hE
  by_contra hyE
  rcases mem_symmDiff.1 hy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ((key y hyE).1 h1)
  · exact h2 ((key y hyE).2 h1)

end TwoThirds
