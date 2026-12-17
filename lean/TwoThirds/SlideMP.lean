import TwoThirds.SlideImage
import TwoThirds.SlideJacobian
import TwoThirds.SlideInv

/-!
# The slide preserves area

* `slide_image_null`: the slide maps null sets to null sets (from `slideG_null`).
* `slide_map_measurable`: the slide is measurable (`slideLocal` is built from measurable pieces).
* `slide_measurePreserving`: the slide preserves the Haar measure of the torus. In the level/phase
  coordinates `(c, σ)` the slide is `σ ↦ σ ± 1 mod P(c)`; on countably many measurable pieces the
  three stages `(u, v) ↦ (c, σ)`, `σ ↦ σ ± 1 - n P(c)` and `(c, σ) ↦ slidePos c σ` are affine with
  determinants `1/a`, `1` and `a` (`SlideAff`), so the slide does not increase area
  (`slideAff_image_le`). The slide and its inverse are inverse off the ridge, so neither changes the
  measure of a measurable set.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-! ### Null sets and measurability -/

/-- The projection of the plane onto the torus maps null sets to null sets. -/
theorem pt_image_null {M : Set (ℝ × ℝ)} (hM : volume M = 0) :
    volume ((fun p : ℝ × ℝ => pt p.1 p.2) '' M) = 0 := by
  have hcov : (fun p : ℝ × ℝ => pt p.1 p.2) '' M ⊆ ⋃ (m : ℤ) (n : ℤ),
      (fun p : ℝ × ℝ => pt p.1 p.2) '' (M ∩ (Ioc (m : ℝ) (m + 1) ×ˢ Ioc (n : ℝ) (n + 1))) := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_iUnion₂.2 ⟨⌈p.1⌉ - 1, ⌈p.2⌉ - 1, p, ⟨hp, ?_, ?_⟩, rfl⟩ <;> push_cast <;>
      constructor <;> linarith [Int.ceil_lt_add_one p.1, Int.le_ceil p.1,
        Int.ceil_lt_add_one p.2, Int.le_ceil p.2]
  exact measure_mono_null hcov (measure_iUnion_null fun m => measure_iUnion_null fun n =>
    slide_push (measure_mono_null inter_subset_left hM) _ _ inter_subset_right)

/-- The slide maps null sets to null sets. -/
theorem slide_image_null (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid)
    {N : Set TwoTorus} (hN : volume N = 0) : volume ((Move.slide x y W h a cw).map '' N) = 0 := by
  obtain ⟨-, hW1, -, -, hh1⟩ := hv
  have hbox : slideBox x y W h ⊆ Ioc x (x + 1) ×ˢ Ioc y (y + 1) := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hpre : volume ((fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' N ∩ slideBox x y W h) = 0 :=
    measure_mono_null (inter_subset_inter_right _ hbox) (slide_pull hN x y)
  refine measure_mono_null (t := N ∪ (fun p : ℝ × ℝ => pt p.1 p.2) ''
    (slideG x y W h a cw '' ((fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' N ∩ slideBox x y W h))) ?_
    (measure_union_null hN (pt_image_null (slideG_null x y W h a cw hpre)))
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzR : z ∈ rect x y W h
  · obtain ⟨p, hp, e0⟩ := hzR
    have e0' : pt p.1 p.2 = z := e0
    subst e0'
    right
    refine ⟨slideG x y W h a cw p, ⟨p, ⟨hz, hp⟩, rfl⟩, ?_⟩
    have e1 : rep ((pt p.1 p.2).1 - (x : UnitAddCircle)) = p.1 - x :=
      slide_rep_sub (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have e2 : rep ((pt p.1 p.2).2 - (y : UnitAddCircle)) = p.2 - y :=
      slide_rep_sub (by linarith [hp.2.1]) (by linarith [hp.2.2])
    simp only [Move.map, if_pos (show pt p.1 p.2 ∈ rect x y W h from ⟨p, hp, rfl⟩), e1, e2]
    rfl
  · left; simp only [Move.map, if_neg hzR]; exact hz

theorem mp_measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem rect_eq_rep {x y W h : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1) :
    rect x y W h = {z : TwoTorus | (0 < rep (z.1 - (x : UnitAddCircle)) ∧
      rep (z.1 - (x : UnitAddCircle)) < W) ∧ (0 < rep (z.2 - (y : UnitAddCircle)) ∧
      rep (z.2 - (y : UnitAddCircle)) < h)} := by
  ext z
  constructor
  · rintro ⟨p, hp, e0⟩
    have e0' : pt p.1 p.2 = z := e0
    subst e0'
    have e1 : rep ((pt p.1 p.2).1 - (x : UnitAddCircle)) = p.1 - x :=
      slide_rep_sub (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have e2 : rep ((pt p.1 p.2).2 - (y : UnitAddCircle)) = p.2 - y :=
      slide_rep_sub (by linarith [hp.2.1]) (by linarith [hp.2.2])
    simp only [mem_setOf_eq, e1, e2]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨(x + rep (z.1 - (x : UnitAddCircle)), y + rep (z.2 - (y : UnitAddCircle))),
      mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · show ((x + rep (z.1 - (x : UnitAddCircle)) : ℝ) : UnitAddCircle) = z.1
      rw [AddCircle.coe_add]
      show (x : UnitAddCircle) + ((AddCircle.equivIco 1 0 (z.1 - (x : UnitAddCircle)) : ℝ) :
        UnitAddCircle) = z.1
      rw [AddCircle.coe_equivIco]; abel
    · show ((y + rep (z.2 - (y : UnitAddCircle)) : ℝ) : UnitAddCircle) = z.2
      rw [AddCircle.coe_add]
      show (y : UnitAddCircle) + ((AddCircle.equivIco 1 0 (z.2 - (y : UnitAddCircle)) : ℝ) :
        UnitAddCircle) = z.2
      rw [AddCircle.coe_equivIco]; abel

theorem rect_measurable {x y W h : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1) :
    MeasurableSet (rect x y W h) := by
  have h1 : Measurable fun z : TwoTorus => rep (z.1 - (x : UnitAddCircle)) :=
    mp_measurable_rep.comp (measurable_fst.sub_const _)
  have h2 : Measurable fun z : TwoTorus => rep (z.2 - (y : UnitAddCircle)) :=
    mp_measurable_rep.comp (measurable_snd.sub_const _)
  rw [rect_eq_rep hW1 hh1]
  exact ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const)).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))

/-- The slide is measurable. -/
theorem slide_map_measurable (x y W h a : ℝ) (cw : Bool) (ha : 0 < a) (hh : 0 < h) (hW1 : W ≤ 1)
    (hh1 : h ≤ 1) : Measurable (Move.slide x y W h a cw).map := by
  classical
  have h1 : Measurable fun z : TwoTorus => rep (z.1 - (x : UnitAddCircle)) :=
    mp_measurable_rep.comp (measurable_fst.sub_const _)
  have h2 : Measurable fun z : TwoTorus => rep (z.2 - (y : UnitAddCircle)) :=
    mp_measurable_rep.comp (measurable_snd.sub_const _)
  have hR : MeasurableSet (rect x y W h) := rect_measurable hW1 hh1
  have hq := (slideLocal_measurable (W := W) ha hh cw).comp (h1.prodMk h2)
  have hpt : Measurable fun p : ℝ × ℝ => pt p.1 p.2 := (slide_mp 0 0).measurable
  show Measurable fun z => if z ∈ rect x y W h then
    pt (x + (slideLocal W h a cw (rep (z.1 - (x : UnitAddCircle)))
      (rep (z.2 - (y : UnitAddCircle)))).1)
      (y + (slideLocal W h a cw (rep (z.1 - (x : UnitAddCircle)))
      (rep (z.2 - (y : UnitAddCircle)))).2) else z
  exact Measurable.ite hR (hpt.comp ((measurable_const.add (measurable_fst.comp hq)).prodMk
    (measurable_const.add (measurable_snd.comp hq)))) measurable_id

/-! ### The slide in the plane preserves area -/

section
variable {x y W h a : ℝ}

/-- The points of the open box whose level lies off the two ridges `2c = h` and `2ac/h = W`. -/
def slideGood (x y W h a : ℝ) : Set (ℝ × ℝ) :=
  slideBox x y W h ∩ {p | 2 * slideLev W h a (p.1 - x) (p.2 - y) < h ∧
    2 * (a * slideLev W h a (p.1 - x) (p.2 - y) / h) < W}

/-- The four lines on which the level `k` is attained. -/
def slideLines (x y W h a k : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = y + k} ∪ {p | p.2 = y + h - k} ∪ {p | p.1 = x + a * k / h} ∪
    {p | p.1 = x + W - a * k / h}

theorem slideLines_null (k : ℝ) : volume (slideLines x y W h a k) = 0 := by
  have h1 : ∀ t : ℝ, volume {p : ℝ × ℝ | p.2 = t} = 0 := fun t => by
    refine measure_mono_null (t := univ ×ˢ {t}) (fun p (hp : p.2 = t) => ⟨mem_univ _, hp⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have h2 : ∀ t : ℝ, volume {p : ℝ × ℝ | p.1 = t} = 0 := fun t => by
    refine measure_mono_null (t := {t} ×ˢ univ) (fun p (hp : p.1 = t) => ⟨hp, mem_univ _⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact measure_union_null (measure_union_null (measure_union_null (h1 _) (h1 _)) (h2 _)) (h2 _)

theorem mem_slideLines (ha : 0 < a) (hh : 0 < h) (p : ℝ × ℝ) :
    p ∈ slideLines x y W h a (slideLev W h a (p.1 - x) (p.2 - y)) := by
  rcases slide_lev_cases W h a (p.1 - x) (p.2 - y) with e | e | e | e
  · refine Or.inl (Or.inl (Or.inl ?_)); show p.2 = y + _; linarith
  · refine Or.inl (Or.inl (Or.inr ?_)); show p.2 = y + h - _; linarith
  · refine Or.inl (Or.inr ?_); show p.1 = x + _; have := (slide_eq_div ha hh).1 e; linarith
  · refine Or.inr ?_; show p.1 = x + W - _; have := (slide_eq_div ha hh).1 e; linarith

theorem slideGood_null (ha : 0 < a) (hh : 0 < h) :
    volume (slideBox x y W h \ slideGood x y W h a) = 0 := by
  refine measure_mono_null (t := slideLines x y W h a (h / 2) ∪
    slideLines x y W h a (W / 2 * h / a)) ?_ (measure_union_null (slideLines_null _)
      (slideLines_null _))
  rintro p ⟨hp, hpg⟩
  have hpg' : ¬ (2 * slideLev W h a (p.1 - x) (p.2 - y) < h ∧
      2 * (a * slideLev W h a (p.1 - x) (p.2 - y) / h) < W) := fun e => hpg ⟨hp, e⟩
  have hm := mem_slideLines (x := x) (y := y) (W := W) ha hh p
  have hcv : slideLev W h a (p.1 - x) (p.2 - y) ≤ p.2 - y :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hcv' : slideLev W h a (p.1 - x) (p.2 - y) ≤ h - (p.2 - y) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hcu : a * slideLev W h a (p.1 - x) (p.2 - y) / h ≤ p.1 - x :=
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hcu' : a * slideLev W h a (p.1 - x) (p.2 - y) / h ≤ W - (p.1 - x) :=
    (slide_le_div ha hh).1 ((min_le_right _ _).trans (min_le_right _ _))
  generalize slideLev W h a (p.1 - x) (p.2 - y) = c at hm hpg' hcv hcv' hcu hcu'
  have ha' := ha.ne'
  have hh' := hh.ne'
  rcases not_and_or.1 hpg' with e | e
  · rw [show c = h / 2 by linarith] at hm
    exact Or.inl hm
  · have e2 : a * c / h = W / 2 := by linarith
    have e3 : c = W / 2 * h / a := by rw [← e2]; field_simp
    rw [e3] at hm
    exact Or.inr hm

theorem slideGood_measurable : MeasurableSet (slideGood x y W h a) := by
  have h1 : Continuous fun p : ℝ × ℝ => 2 * slideLev W h a (p.1 - x) (p.2 - y) := by
    unfold slideLev; fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => 2 * (a * slideLev W h a (p.1 - x) (p.2 - y) / h) := by
    unfold slideLev; fun_prop
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    ((measurableSet_lt h1.measurable measurable_const).inter
      (measurableSet_lt h2.measurable measurable_const))

theorem slideG_measurable (ha : 0 < a) (hh : 0 < h) (b : Bool) :
    Measurable (slideG x y W h a b) := by
  have := (slideLocal_measurable (W := W) ha hh b).comp
    ((measurable_fst.sub_const x).prodMk (measurable_snd.sub_const y))
  show Measurable fun p : ℝ × ℝ => (x + (slideLocal W h a b (p.1 - x) (p.2 - y)).1,
    y + (slideLocal W h a b (p.1 - x) (p.2 - y)).2)
  exact (measurable_const.add (measurable_fst.comp this)).prodMk
    (measurable_const.add (measurable_snd.comp this))

/-- The slide maps the good set into itself, and the inverse slide undoes it there. -/
theorem slideGood_inv (ha : 0 < a) (hh : 0 < h) (b : Bool) {p : ℝ × ℝ}
    (hp : p ∈ slideGood x y W h a) :
    slideG x y W h a b p ∈ slideGood x y W h a ∧
      slideG x y W h a (!b) (slideG x y W h a b p) = p := by
  obtain ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hg1, hg2⟩ := hp
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := slide_local_inv' (W := W) ha hh b (u := p.1 - x)
    (v := p.2 - y) (by linarith) (by linarith) (by linarith) (by linarith) hg1 hg2
  have e1 : (slideG x y W h a b p).1 - x = (slideLocal W h a b (p.1 - x) (p.2 - y)).1 := by
    simp only [slideG]; ring
  have e2 : (slideG x y W h a b p).2 - y = (slideLocal W h a b (p.1 - x) (p.2 - y)).2 := by
    simp only [slideG]; ring
  refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩, ?_⟩
  · show 2 * slideLev W h a ((slideG x y W h a b p).1 - x) ((slideG x y W h a b p).2 - y) < h
    rw [e1, e2, i5]; exact hg1
  · show 2 * (a * slideLev W h a ((slideG x y W h a b p).1 - x)
      ((slideG x y W h a b p).2 - y) / h) < W
    rw [e1, e2, i5]; exact hg2
  · show (x + (slideLocal W h a (!b) ((slideG x y W h a b p).1 - x)
      ((slideG x y W h a b p).2 - y)).1, y + (slideLocal W h a (!b)
      ((slideG x y W h a b p).1 - x) ((slideG x y W h a b p).2 - y)).2) = p
    rw [e1, e2, i6]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

theorem slideG_le (ha : 0 < a) (hh : 0 < h) (b : Bool) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' D) ≤ volume (slideBox x y W h ∩ D) := by
  have hKS : slideGood x y W h a ⊆
      {p : ℝ × ℝ | slidePer W h a (slideLev W h a (p.1 - x) (p.2 - y)) ≠ 0} := by
    rintro p ⟨-, hg1, hg2⟩
    show slidePer W h a (slideLev W h a (p.1 - x) (p.2 - y)) ≠ 0
    generalize slideLev W h a (p.1 - x) (p.2 - y) = c at hg1 hg2
    unfold slidePer slideTh slideTv
    have t1 : 0 < (W - a * c / h - a * c / h) / a := div_pos (by linarith) ha
    have t2 : 0 < (h - c - c) / h := div_pos (by linarith) hh
    exact ne_of_gt (by linarith)
  calc volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' D)
      ≤ volume ((slideBox x y W h \ slideGood x y W h a) ∪
          slideG x y W h a (!b) '' (slideGood x y W h a ∩ D)) := by
        refine measure_mono ?_
        rintro p ⟨hpB, hpD⟩
        by_cases hpK : p ∈ slideGood x y W h a
        · obtain ⟨hK, hinv⟩ := slideGood_inv ha hh b hpK
          exact Or.inr ⟨_, ⟨hK, hpD⟩, hinv⟩
        · exact Or.inl ⟨hpB, hpK⟩
    _ ≤ volume (slideBox x y W h \ slideGood x y W h a) +
          volume (slideG x y W h a (!b) '' (slideGood x y W h a ∩ D)) := measure_union_le _ _
    _ = volume (slideG x y W h a (!b) '' (slideGood x y W h a ∩ D)) := by
        rw [slideGood_null ha hh, zero_add]
    _ ≤ volume (slideGood x y W h a ∩ D) := by
        have := slideAff_image_le (slideG_aff (W := W) ha hh x y (!b))
          (slideGood_measurable.inter hD) (inter_subset_left.trans hKS)
        rwa [abs_one, ENNReal.ofReal_one, one_mul] at this
    _ ≤ volume (slideBox x y W h ∩ D) := measure_mono (inter_subset_inter_left _ inter_subset_left)

/-- The slide in the plane preserves the area of the box. -/
theorem slideG_eq (ha : 0 < a) (hh : 0 < h) (b : Bool) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' D) = volume (slideBox x y W h ∩ D) := by
  have hG := slideG_measurable (x := x) (y := y) (W := W) ha hh b
  have h2 := slideG_le (x := x) (y := y) (W := W) ha hh b hD.compl
  have e1 : volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' D) +
      volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' Dᶜ) = volume (slideBox x y W h) := by
    rw [preimage_compl, ← diff_eq]; exact measure_inter_add_diff _ (hG hD)
  have e2 : volume (slideBox x y W h ∩ D) + volume (slideBox x y W h ∩ Dᶜ) =
      volume (slideBox x y W h) := by
    rw [← diff_eq]; exact measure_inter_add_diff _ hD
  have hbox : volume (slideBox x y W h) < ⊤ := by
    rw [slideBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfin : volume (slideBox x y W h ∩ Dᶜ) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hbox).ne
  refine le_antisymm (slideG_le ha hh b hD) (ENNReal.le_of_add_le_add_right hfin ?_)
  calc volume (slideBox x y W h ∩ D) + volume (slideBox x y W h ∩ Dᶜ)
      = volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' D) +
          volume (slideBox x y W h ∩ slideG x y W h a b ⁻¹' Dᶜ) := by rw [e1, e2]
    _ ≤ _ := add_le_add le_rfl h2

end

/-! ### The torus -/

/-- Inside the rectangle the slide is `pt ∘ slideG`. -/
theorem slide_map_pt {x y W h a : ℝ} (cw : Bool) (hW1 : W ≤ 1) (hh1 : h ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ slideBox x y W h) :
    (Move.slide x y W h a cw).map (pt p.1 p.2) =
      pt (slideG x y W h a cw p).1 (slideG x y W h a cw p).2 := by
  have e1 : rep ((pt p.1 p.2).1 - (x : UnitAddCircle)) = p.1 - x :=
    slide_rep_sub (by linarith [hp.1.1]) (by linarith [hp.1.2])
  have e2 : rep ((pt p.1 p.2).2 - (y : UnitAddCircle)) = p.2 - y :=
    slide_rep_sub (by linarith [hp.2.1]) (by linarith [hp.2.2])
  simp only [Move.map, if_pos (show pt p.1 p.2 ∈ rect x y W h from ⟨p, hp, rfl⟩), e1, e2]
  rfl

/-- A measurable subset of the rectangle has the area of its preimage in the box. -/
theorem slide_transfer {x y W h : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1) {S : Set TwoTorus}
    (hS : MeasurableSet S) (hSR : S ⊆ rect x y W h) :
    volume S = volume ((fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' S ∩ slideBox x y W h) := by
  have hpt : Measurable fun p : ℝ × ℝ => pt p.1 p.2 := (slide_mp 0 0).measurable
  have hBU : slideBox x y W h ⊆ Ioc x (x + 1) ×ˢ Ioc y (y + 1) := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hinj : ∀ q ∈ Ioc x (x + 1) ×ˢ Ioc y (y + 1), ∀ p ∈ Ioc x (x + 1) ×ˢ Ioc y (y + 1),
      pt q.1 q.2 = pt p.1 p.2 → q = p := by
    intro q hq p hp e
    have e1 : (q.1 : UnitAddCircle) = p.1 := congrArg Prod.fst e
    have e2 : (q.2 : UnitAddCircle) = p.2 := congrArg Prod.snd e
    have f1 : (AddCircle.equivIoc 1 x (q.1 : UnitAddCircle) : ℝ) =
        AddCircle.equivIoc 1 x (p.1 : UnitAddCircle) := by rw [e1]
    have f2 : (AddCircle.equivIoc 1 y (q.2 : UnitAddCircle) : ℝ) =
        AddCircle.equivIoc 1 y (p.2 : UnitAddCircle) := by rw [e2]
    rw [AddCircle.equivIoc_coe_of_mem hq.1, AddCircle.equivIoc_coe_of_mem hp.1] at f1
    rw [AddCircle.equivIoc_coe_of_mem hq.2, AddCircle.equivIoc_coe_of_mem hp.2] at f2
    exact Prod.ext f1 f2
  rw [← (slide_mp x y).measure_preimage hS.nullMeasurableSet, Measure.restrict_apply (hpt hS)]
  congr 1
  ext p
  constructor
  · rintro ⟨hpS, hpU⟩
    obtain ⟨q, hq, e⟩ := hSR hpS
    have := hinj q (hBU hq) p hpU e
    rw [this] at hq
    exact ⟨hpS, hq⟩
  · rintro ⟨hpS, hpB⟩
    exact ⟨hpS, hBU hpB⟩

/-- The slide preserves the Haar measure of the torus. -/
theorem slide_measurePreserving (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    MeasurePreserving (Move.slide x y W h a cw).map volume volume := by
  obtain ⟨-, hW1, ha, hah, hh1⟩ := hv
  have hh : 0 < h := by linarith
  have hmeas := slide_map_measurable x y W h a cw ha hh hW1 hh1
  have hpt : Measurable fun p : ℝ × ℝ => pt p.1 p.2 := (slide_mp 0 0).measurable
  have hR := rect_measurable (x := x) (y := y) hW1 hh1
  have hfix : ∀ z, z ∉ rect x y W h → (Move.slide x y W h a cw).map z = z := fun z hz => by
    simp only [Move.map, if_neg hz]
  refine ⟨hmeas, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hmeas hB,
    ← measure_inter_add_diff ((Move.slide x y W h a cw).map ⁻¹' B) hR,
    ← measure_inter_add_diff B hR]
  have d1 : (Move.slide x y W h a cw).map ⁻¹' B \ rect x y W h = B \ rect x y W h := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (Move.slide x y W h a cw).map z ∈ B := h1
      rw [hfix z h2] at h1'
      exact ⟨h1', h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      show (Move.slide x y W h a cw).map z ∈ B
      rw [hfix z h2]; exact h1
  rw [d1, slide_transfer hW1 hh1 ((hmeas hB).inter hR) inter_subset_right,
    slide_transfer hW1 hh1 (hB.inter hR) inter_subset_right]
  congr 1
  have q1 : (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' ((Move.slide x y W h a cw).map ⁻¹' B ∩
      rect x y W h) ∩ slideBox x y W h = slideBox x y W h ∩
        slideG x y W h a cw ⁻¹' ((fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' B) := by
    ext p
    constructor
    · rintro ⟨⟨h1, -⟩, hp⟩
      have h1' : (Move.slide x y W h a cw).map (pt p.1 p.2) ∈ B := h1
      rw [slide_map_pt cw hW1 hh1 hp] at h1'
      exact ⟨hp, h1'⟩
    · rintro ⟨hp, h1⟩
      refine ⟨⟨?_, ⟨p, hp, rfl⟩⟩, hp⟩
      show (Move.slide x y W h a cw).map (pt p.1 p.2) ∈ B
      rw [slide_map_pt cw hW1 hh1 hp]; exact h1
  have q2 : (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' (B ∩ rect x y W h) ∩ slideBox x y W h =
      slideBox x y W h ∩ (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨⟨h1, -⟩, hp⟩; exact ⟨hp, h1⟩
    · rintro ⟨hp, h1⟩; exact ⟨⟨h1, ⟨p, hp, rfl⟩⟩, hp⟩
  rw [q1, q2]
  exact slideG_eq ha hh cw (hpt hB)

end TwoThirds
