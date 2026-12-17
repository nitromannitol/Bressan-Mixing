import TwoThirds.SlideCcw

/-!
# The effect of `slide(G)` (Section 3.4, tex 325-341)

The span `[x₀, x₀ + S]` of a group is cut into the rectangles `G_k = rect x₀ (k h) S h`,
`k < M = 2/H`, `h = H/2`, and `slide(G)` makes `slide_a(G_k)` for even `k` and its inverse (the
counterclockwise slide) for odd `k`, with `a = r/2 = ρ/4` (`slideGroup`).

* `grp_group_agree`: by Lemma 2.4 (`lemma_2_4`, `lemma_2_4_ccw`) applied to each `G_k`, the image of
  `X` agrees on `G_k` with `slideImageS … (±a) X`; the `G_k` are disjoint, so each slide only
  changes its own rectangle.
* `grp_read_eq`: away from the ends (`a` from each end of the span) and off the ridge, this is `X` read
  at `z + (a, 0)` on `ℒ` and at `z - (a, 0)` on `ℛ = rowsR H` (`slideRead`).
* `read_middle`: if `X` agrees with the pattern (3.5) (`middle`), the reading agrees with
  `C_{h,r}` (`checker`), on the set `slideRead E` of points read in the region `E` where `X`
  agrees with (3.5); this is (3.6): a finished column at `ir` moves to `ir - a` on `ℒ` and to
  `ir + a` on `ℛ`.
* `slide_group` assembles these with the cost `(2/H)(aS + h²) ≤ S/m + H` (tex 329).
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

/-! ### Points of the torus -/

theorem grp_coe_rep (w : UnitAddCircle) : ((rep w : ℝ) : UnitAddCircle) = w := AddCircle.coe_equivIco

theorem grp_rep_bounds (w : UnitAddCircle) : 0 ≤ rep w ∧ rep w < 1 := by
  have := (AddCircle.equivIco 1 0 w).2
  have h2 : ((AddCircle.equivIco 1 0 w : ℝ)) < 1 := by simpa using this.2
  exact ⟨this.1, h2⟩

theorem grp_rep_coe_of {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : rep (y : UnitAddCircle) = y :=
  AddCircle.equivIco_coe_of_mem ⟨h0, by rw [zero_add]; exact h1⟩

theorem grp_rep_sub_of {w : UnitAddCircle} {α : ℝ} (hα : 0 ≤ α) (h0 : α < rep w) :
    rep (w - (α : UnitAddCircle)) = rep w - α := by
  conv_lhs => rw [← grp_coe_rep w]
  exact slide_rep_sub (by linarith) (by linarith [grp_rep_bounds w])

theorem grp_rect_rep {α β W h : ℝ} (hα : 0 ≤ α) (hαW : α + W ≤ 1) (hβ : 0 ≤ β) (hβh : β + h ≤ 1)
    {z : TwoTorus} : z ∈ rect α β W h ↔
      (α < rep z.1 ∧ rep z.1 < α + W) ∧ (β < rep z.2 ∧ rep z.2 < β + h) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e1 : rep (p.1 : UnitAddCircle) = p.1 := grp_rep_coe_of (by linarith [hp.1.1])
      (by linarith [hp.1.2])
    have e2 : rep (p.2 : UnitAddCircle) = p.2 := grp_rep_coe_of (by linarith [hp.2.1])
      (by linarith [hp.2.2])
    exact ⟨e1 ▸ hp.1, e2 ▸ hp.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(rep z.1, rep z.2), mk_mem_prod h1 h2, Prod.ext (grp_coe_rep _) (grp_coe_rep _)⟩

theorem grp_rect_mono {α β w h α' β' W H : ℝ} (h1 : α' ≤ α) (h2 : α + w ≤ α' + W) (h3 : β' ≤ β)
    (h4 : β + h ≤ β' + H) : rect α β w h ⊆ rect α' β' W H := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, mk_mem_prod ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩

theorem grp_pt_shift (α β s : ℝ) (z : TwoTorus) :
    pt (α + (rep (z.1 - (α : UnitAddCircle)) + s)) (β + rep (z.2 - (β : UnitAddCircle))) =
      z + pt s 0 := by
  refine Prod.ext ?_ ?_
  · show ((α + (rep (z.1 - (α : UnitAddCircle)) + s) : ℝ) : UnitAddCircle) =
      z.1 + (s : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_add, grp_coe_rep]; abel
  · show ((β + rep (z.2 - (β : UnitAddCircle)) : ℝ) : UnitAddCircle) =
      z.2 + ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, grp_coe_rep, AddCircle.coe_zero]; abel

theorem grp_pt_neg (s : ℝ) (z : TwoTorus) : z + pt (-s) 0 = z - pt s 0 := by
  refine Prod.ext ?_ ?_
  · show z.1 + ((-s : ℝ) : UnitAddCircle) = z.1 - (s : UnitAddCircle)
    rw [AddCircle.coe_neg, sub_eq_add_neg]
  · show z.2 + ((0 : ℝ) : UnitAddCircle) = z.2 - ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_zero, add_zero, sub_zero]

theorem grp_trans_null {M : Set TwoTorus} (hM : volume M = 0) (g : TwoTorus) :
    volume ((fun z => z + g) ⁻¹' M) = 0 := by
  have e : (fun z => z + g) = (fun z => g + z) := funext fun z => add_comm z g
  rw [e]
  have hmp : MeasurePreserving (fun z : TwoTorus => g + z) volume volume :=
    (measurePreserving_add_left volume g.1).prod (measurePreserving_add_left volume g.2)
  exact hmp.quasiMeasurePreserving.preimage_null hM

/-! ### Agreement up to null sets -/

theorem grp_agree_of_eq {A B E : Set TwoTorus} (h : ∀ z ∈ E, (z ∈ A ↔ z ∈ B)) : AgreeOn A B E := by
  refine measure_mono_null (fun z hz => ?_) measure_empty
  have := h z hz.2
  rcases mem_symmDiff.1 hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (this.1 h1)
  · exact h2 (this.2 h1)

theorem grp_agree_trans {A B C E : Set TwoTorus} (h1 : AgreeOn A B E) (h2 : AgreeOn B C E) :
    AgreeOn A C E := by
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)
  rcases symmDiff_triangle A B C hz.1 with h | h
  · exact Or.inl ⟨h, hz.2⟩
  · exact Or.inr ⟨h, hz.2⟩

theorem grp_agree_mono {A B E E' : Set TwoTorus} (hE : E' ⊆ E) (h : AgreeOn A B E) :
    AgreeOn A B E' :=
  measure_mono_null (inter_subset_inter_right _ hE) h

/-- `X` contains or misses each of the two end rectangles of width `3a/2` of `rect α β W h`. -/
def EndsOK (α β W h a : ℝ) (X : Set TwoTorus) : Prop :=
  (volume (rect α β (3 * a / 2) h \ X) = 0 ∨ volume (rect α β (3 * a / 2) h ∩ X) = 0) ∧
  (volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0 ∨
    volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h ∩ X) = 0)

theorem grp_null_diff_congr {X Y E R : Set TwoTorus} (hXY : AgreeOn Y X R) (hE : E ⊆ R) :
    volume (E \ Y) = 0 ↔ volume (E \ X) = 0 :=
  ⟨fun h0 => measure_mono_null (fun x hx => by
      by_cases hy : x ∈ Y
      · exact Or.inr ⟨mem_symmDiff.2 (Or.inl ⟨hy, hx.2⟩), hE hx.1⟩
      · exact Or.inl ⟨hx.1, hy⟩) (measure_union_null h0 hXY),
   fun h0 => measure_mono_null (fun x hx => by
      by_cases hy : x ∈ X
      · exact Or.inr ⟨mem_symmDiff.2 (Or.inr ⟨hy, hx.2⟩), hE hx.1⟩
      · exact Or.inl ⟨hx.1, hy⟩) (measure_union_null h0 hXY)⟩

theorem grp_null_inter_congr {X Y E R : Set TwoTorus} (hXY : AgreeOn Y X R) (hE : E ⊆ R) :
    volume (E ∩ X) = 0 → volume (E ∩ Y) = 0 := fun h0 =>
  measure_mono_null (fun x hx => by
    by_cases hy : x ∈ X
    · exact Or.inl ⟨hx.1, hy⟩
    · exact Or.inr ⟨mem_symmDiff.2 (Or.inl ⟨hx.2, hy⟩), hE hx.1⟩) (measure_union_null h0 hXY)

theorem grp_endsOK_congr {α β W h a : ℝ} {X Y : Set TwoTorus} (hW : 3 * a / 2 ≤ W)
    (hXY : AgreeOn Y X (rect α β W h)) (hX : EndsOK α β W h a X) : EndsOK α β W h a Y := by
  have s1 : rect α β (3 * a / 2) h ⊆ rect α β W h := grp_rect_mono le_rfl (by linarith) le_rfl le_rfl
  have s2 : rect (α + W - 3 * a / 2) β (3 * a / 2) h ⊆ rect α β W h :=
    grp_rect_mono (by linarith) (by linarith) le_rfl le_rfl
  exact ⟨hX.1.imp (grp_null_diff_congr hXY s1).2 (grp_null_inter_congr hXY s1),
    hX.2.imp (grp_null_diff_congr hXY s2).2 (grp_null_inter_congr hXY s2)⟩

/-! ### The image of one rectangle depends only on the set in it -/

theorem grp_slideImageS_congr {α β W h a s : ℝ} (hα : 0 ≤ α) (hαW : α + W ≤ 1) (hβ : 0 ≤ β)
    (hβh : β + h ≤ 1) (hW : 3 * a / 2 ≤ W) {X Y : Set TwoTorus}
    (hXY : AgreeOn Y X (rect α β W h)) :
    AgreeOn (slideImageS α β W h a s Y) (slideImageS α β W h a s X) (rect α β W h) := by
  have s1 : rect α β (3 * a / 2) h ⊆ rect α β W h := grp_rect_mono le_rfl (by linarith) le_rfl le_rfl
  have s2 : rect (α + W - 3 * a / 2) β (3 * a / 2) h ⊆ rect α β W h :=
    grp_rect_mono (by linarith) (by linarith) le_rfl le_rfl
  refine measure_mono_null (t := (fun z => z + pt s 0) ⁻¹' ((Y ∆ X) ∩ rect α β W h) ∪
    (fun z => z + pt (-s) 0) ⁻¹' ((Y ∆ X) ∩ rect α β W h)) (fun z hz => ?_)
    (measure_union_null (grp_trans_null hXY _) (grp_trans_null hXY _))
  by_contra hzB
  have hzR := hz.2
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := (grp_rect_rep hα hαW hβ hβh).1 hzR
  have hv := grp_rep_sub_of hβ hy0 (w := z.2)
  have key : ∀ (g : TwoTorus) (t : ℝ),
      pt (α + t) (β + rep (z.2 - (β : UnitAddCircle))) = z + g →
      z + g ∉ (Y ∆ X) ∩ rect α β W h →
      (slideExt α β W h a Y t (rep (z.2 - (β : UnitAddCircle))) ↔
        slideExt α β W h a X t (rep (z.2 - (β : UnitAddCircle)))) := by
    intro g t e hg
    have hYX : 0 < t → t < W → (z + g ∈ Y ↔ z + g ∈ X) := fun h0 h1 => by
      have hR : z + g ∈ rect α β W h := by
        rw [← e, hv]
        exact ⟨_, mk_mem_prod ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, rfl⟩
      by_contra hne
      exact hg ⟨mem_symmDiff.2 (by tauto), hR⟩
    unfold slideExt
    rw [grp_null_diff_congr hXY s1, grp_null_diff_congr hXY s2, e]
    constructor
    · rintro (h' | h' | ⟨h0, h1, h2⟩)
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h0, h1, (hYX h0 h1).1 h2⟩)
    · rintro (h' | h' | ⟨h0, h1, h2⟩)
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h0, h1, (hYX h0 h1).2 h2⟩)
  have k1 := key _ _ (grp_pt_shift α β s z) (fun h' => hzB (Or.inl h'))
  have k2 := key _ (rep (z.1 - (α : UnitAddCircle)) - s)
    (by rw [sub_eq_add_neg]; exact grp_pt_shift α β (-s) z) (fun h' => hzB (Or.inr h'))
  have hiff : z ∈ slideImageS α β W h a s Y ↔ z ∈ slideImageS α β W h a s X := by
    simp only [slideImageS, mem_setOf_eq, hzR, not_true_eq_false, false_and, false_or, true_and,
      k1, k2]
  rcases mem_symmDiff.1 hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.1 h1)
  · exact h2 (hiff.2 h1)

/-! ### `slide(G)` -/

/-- The shift of the reading in `G_k`: `a` for even `k`, `-a` for odd `k`. -/
def gShift (a : ℝ) (k : ℕ) : ℝ := if Even k then a else -a

/-- `slide_a(G_k)^{(-1)^k}`: the slide of `G_k = rect x₀ (k h) S h`, clockwise for even `k` and
counterclockwise (the inverse) for odd `k`. -/
def gMove (x₀ S h a : ℝ) (k : ℕ) : Move := Move.slide x₀ (k * h) S h a (decide (Even k))

/-- `slide(G) = ∏_{k < n} slide_a(G_k)^{(-1)^k}`, from `k = 0` to `k = n - 1`. -/
def slideGroup (x₀ S h a : ℝ) (n : ℕ) : List Move := (List.range n).map (gMove x₀ S h a)

theorem grp_compose_snoc (l : List Move) (μ : Move) : compose (l ++ [μ]) = μ.map ∘ compose l := by
  funext z; simp [compose, List.foldl_append]

theorem grp_gstep {x₀ S h a : ℝ} (k : ℕ) (Y : Set TwoTorus) (ha : 0 < a) (hah : a ≤ h)
    (hW : 3 * a < S) (hW1 : S ≤ 1) (hh1 : h ≤ 1) (hY : EndsOK x₀ (k * h) S h a Y) :
    AgreeOn ((gMove x₀ S h a k).map '' Y) (slideImageS x₀ (k * h) S h a (gShift a k) Y) univ := by
  unfold gMove gShift
  by_cases hk : Even k
  · rw [decide_eq_true hk, if_pos hk]
    exact lemma_2_4 x₀ (k * h) S h a Y ha hah hW hW1 hh1 hY.1 hY.2
  · rw [decide_eq_false hk, if_neg hk]
    exact lemma_2_4_ccw x₀ (k * h) S h a Y ha hah hW hW1 hh1 hY.1 hY.2

theorem grp_rows_eq {h : ℝ} (hh : 0 < h) {k n : ℕ} {y : ℝ} (h1 : k * h < y) (h2 : y < k * h + h)
    (h3 : n * h < y) (h4 : y < n * h + h) : k = n := by
  have e1 : (k : ℝ) < n + 1 := lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * h < (n + 1) * h)
    hh.le
  have e2 : (n : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * h < (k + 1) * h)
    hh.le
  have : k < n + 1 := by exact_mod_cast e1
  have : n < k + 1 := by exact_mod_cast e2
  omega

/-- The image of `X` under the first `n` slides agrees on `G_k` with the image of Lemma 2.4 if
`k < n`, and with `X` otherwise. -/
theorem grp_group_agree {x₀ S h a : ℝ} {M : ℕ} (hM : (M : ℝ) * h = 1) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (ha : 0 < a) (hah : a ≤ h) (hW : 3 * a < S) {X : Set TwoTorus}
    (hX : ∀ k < M, EndsOK x₀ (k * h) S h a X) : ∀ n ≤ M, ∀ k < M,
      AgreeOn (compose (slideGroup x₀ S h a n) '' X)
        (if k < n then slideImageS x₀ (k * h) S h a (gShift a k) X else X) (rect x₀ (k * h) S h)
  | 0 => fun _ k _ => by
    have : compose (slideGroup x₀ S h a 0) '' X = X := by simp [slideGroup, compose]
    rw [this, if_neg (Nat.not_lt_zero k)]
    exact grp_agree_of_eq fun _ _ => Iff.rfl
  | n + 1 => fun hn k hk => by
    have hh : 0 < h := by linarith
    have hrow : ∀ j < M, (j : ℝ) * h + h ≤ 1 := fun j hj => by
      have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
      nlinarith
    have hh1 : h ≤ 1 := by have := hrow 0 (by omega); simp at this; linarith
    have IH := grp_group_agree hM hx₀ hS1 ha hah hW hX n (by omega)
    have hR : ∀ j < M, ∀ z, z ∈ rect x₀ (j * h) S h ↔ (x₀ < rep z.1 ∧ rep z.1 < x₀ + S) ∧
        (j * h < rep z.2 ∧ rep z.2 < j * h + h) := fun j hj z =>
      grp_rect_rep hx₀ hS1 (by positivity) (hrow j hj)
    have hYn : AgreeOn (compose (slideGroup x₀ S h a n) '' X) X (rect x₀ (n * h) S h) := by
      have := IH n (by omega); rwa [if_neg (lt_irrefl n)] at this
    have hstep := grp_gstep (x₀ := x₀) (S := S) n _ ha hah hW (by linarith) hh1
      (grp_endsOK_congr (by linarith) hYn (hX n (by omega)))
    have himg : compose (slideGroup x₀ S h a (n + 1)) '' X =
        (gMove x₀ S h a n).map '' (compose (slideGroup x₀ S h a n) '' X) := by
      simp only [slideGroup, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [grp_compose_snoc, image_comp]
    rw [himg]
    by_cases hkn : k = n
    · subst hkn
      rw [if_pos (Nat.lt_succ_self k)]
      exact grp_agree_trans (grp_agree_mono (subset_univ _) hstep)
        (grp_slideImageS_congr hx₀ hS1 (by positivity) (hrow k hk) (by linarith) hYn)
    · simp only [show k < n + 1 ↔ k < n by omega]
      refine grp_agree_trans (grp_agree_mono (subset_univ _) hstep)
        (grp_agree_trans (grp_agree_of_eq fun z hz => ?_) (IH k hk))
      have hzn : z ∉ rect x₀ (n * h) S h := fun hz' =>
        hkn (grp_rows_eq hh ((hR k hk z).1 hz).2.1 ((hR k hk z).1 hz).2.2
          ((hR n (by omega) z).1 hz').2.1 ((hR n (by omega) z).1 hz').2.2)
      simp only [slideImageS, mem_setOf_eq, hzn, not_false_eq_true, true_and, false_and,
        or_false]

/-! ### Reading the image at `z ± (a, 0)` -/

/-- `X` read at `z - (a, 0)` on `ℛ = rowsR H` and at `z + (a, 0)` on `ℒ` (tex 337). -/
def slideRead (H a : ℝ) (X : Set TwoTorus) : Set TwoTorus :=
  {z | (z ∈ rowsR H → z - pt a 0 ∈ X) ∧ (z ∉ rowsR H → z + pt a 0 ∈ X)}

theorem grp_pt_neg' (s : ℝ) (z : TwoTorus) : z - pt (-s) 0 = z + pt s 0 := by
  rw [← grp_pt_neg, neg_neg]

theorem grp_fract_row {h v : ℝ} (hh : 0 < h) (hv0 : 0 ≤ v) (hvh : v < h) (k : ℕ) :
    Int.fract ((k * h + v) / (2 * h)) = (if Even k then 0 else 1 / 2) + v / (2 * h) := by
  have hq0 : 0 ≤ v / (2 * h) := div_nonneg hv0 (by positivity)
  have hq1 : v / (2 * h) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  rw [Int.fract_eq_iff]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [if_pos (even_two_mul j)]
    refine ⟨by linarith, by linarith, j, ?_⟩
    field_simp
    push_cast
    ring
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))]
    refine ⟨by linarith, by linarith, j, ?_⟩
    field_simp
    push_cast
    ring

/-- `G_k` meets `ℛ = rowsR H` (`H = 2h`) in its upper half for even `k` and in its lower half for
odd `k` (tex 325). -/
theorem grp_rows_iff {h : ℝ} (hh : 0 < h) (k : ℕ) {z : TwoTorus} (hy0 : k * h < rep z.2)
    (hy1 : rep z.2 < k * h + h) (hv : rep z.2 ≠ k * h + h / 2) :
    z ∈ rowsR (2 * h) ↔ (Even k ↔ k * h + h / 2 < rep z.2) := by
  have hf := grp_fract_row hh (v := rep z.2 - k * h) (by linarith) (by linarith) k
  rw [show (k : ℝ) * h + (rep z.2 - k * h) = rep z.2 by ring] at hf
  have q1 : (rep z.2 - k * h) / (2 * h) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  unfold rowsR
  rw [mem_setOf_eq, hf]
  rcases lt_or_gt_of_ne hv with e | e
  · have q4 : (rep z.2 - k * h) / (2 * h) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have q0 : 0 < (rep z.2 - k * h) / (2 * h) := div_pos (by linarith) (by positivity)
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, true_iff]
      exact ⟨fun H => absurd H.1 (not_le.2 (by linarith)), fun H => absurd H (not_lt.2 e.le)⟩
    · simp only [hk, ↓reduceIte, false_iff]
      exact ⟨fun _ => not_lt.2 e.le, fun _ => ⟨by linarith, by linarith⟩⟩
  · have q4 : 1 / 4 < (rep z.2 - k * h) / (2 * h) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, true_iff]
      exact ⟨fun _ => e, fun _ => ⟨by linarith, by linarith⟩⟩
    · simp only [hk, ↓reduceIte, false_iff]
      exact ⟨fun H => absurd H.2 (not_lt.2 (by linarith)), fun H => absurd e H⟩

/-- Off the ridge and `a` away from the ends, the image of Lemma 2.4 on `G_k` is `X` read at
`z + (a, 0)` on `ℒ` and at `z - (a, 0)` on `ℛ`. -/
theorem grp_read_eq {x₀ S h a : ℝ} {k : ℕ} (hh : 0 < h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) (hSa : 2 * a < S) {X : Set TwoTorus}
    {z : TwoTorus} (hz : z ∈ rect (x₀ + a) (k * h) (S - 2 * a) h)
    (hv : rep z.2 ≠ k * h + h / 2) :
    z ∈ slideImageS x₀ (k * h) S h a (gShift a k) X ↔ z ∈ slideRead (2 * h) a X := by
  have hk0 : (0 : ℝ) ≤ k * h := by positivity
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := (grp_rect_rep (by linarith) (by linarith) hk0 hrow).1 hz
  have hzR : z ∈ rect x₀ (k * h) S h :=
    (grp_rect_rep hx₀ hS1 hk0 hrow).2 ⟨⟨by linarith, by linarith⟩, ⟨hy0, hy1⟩⟩
  have hu := grp_rep_sub_of hx₀ (show x₀ < rep z.1 by linarith) (w := z.1)
  have hv' := grp_rep_sub_of hk0 hy0 (w := z.2)
  have hrows := grp_rows_iff hh k hy0 hy1 hv
  obtain ⟨s, hsdef⟩ : ∃ s, gShift a k = s := ⟨_, rfl⟩
  have hs : s = a ∨ s = -a := by rw [← hsdef]; unfold gShift; split_ifs <;> simp
  have m1 : 0 < rep (z.1 - (x₀ : UnitAddCircle)) + s := by rcases hs with e | e <;> rw [e, hu] <;> linarith
  have m2 : rep (z.1 - (x₀ : UnitAddCircle)) + s < S := by rcases hs with e | e <;> rw [e, hu] <;> linarith
  have m3 : 0 < rep (z.1 - (x₀ : UnitAddCircle)) - s := by rcases hs with e | e <;> rw [e, hu] <;> linarith
  have m4 : rep (z.1 - (x₀ : UnitAddCircle)) - s < S := by rcases hs with e | e <;> rw [e, hu] <;> linarith
  simp only [slideImageS, mem_setOf_eq, hzR, not_true_eq_false, false_and, false_or, true_and,
    hsdef]
  rw [slideExt_mid m1 m2, slideExt_mid m3 m4, grp_pt_shift, sub_eq_add_neg _ s, grp_pt_shift, grp_pt_neg, hv']
  unfold slideRead
  rw [mem_setOf_eq, hrows]
  have hvne : rep z.2 - k * h ≠ h / 2 := fun e => hv (by linarith)
  by_cases hk : Even k
  · obtain rfl : s = a := by rw [← hsdef]; simp [gShift, hk]
    rcases lt_or_gt_of_ne hvne with e | e
    · have e' : ¬ (k * h + h / 2 < rep z.2) := not_lt.2 (by linarith)
      have e'' : ¬ (h / 2 < rep z.2 - k * h) := not_lt.2 e.le
      simp only [hk, e, e', e'', true_iff, true_and, false_and, or_false, not_false_eq_true,
        true_implies, false_implies]
    · have e' : k * h + h / 2 < rep z.2 := by linarith
      have e'' : ¬ (rep z.2 - k * h < h / 2) := not_lt.2 e.le
      simp only [hk, e, e', e'', true_and, false_and, false_or, not_true_eq_false,
        true_implies, false_implies, and_true]
  · obtain rfl : s = -a := by rw [← hsdef]; simp [gShift, hk]
    rw [grp_pt_neg, grp_pt_neg']
    rcases lt_or_gt_of_ne hvne with e | e
    · have e' : ¬ (k * h + h / 2 < rep z.2) := not_lt.2 (by linarith)
      have e'' : ¬ (h / 2 < rep z.2 - k * h) := not_lt.2 e.le
      simp only [hk, e, e', e'', true_and, false_and, or_false, not_true_eq_false,
        true_implies, false_implies, and_true, iff_self, iff_false, false_iff, not_false_eq_true]
    · have e' : k * h + h / 2 < rep z.2 := by linarith
      have e'' : ¬ (rep z.2 - k * h < h / 2) := not_lt.2 e.le
      simp only [hk, e, e', e'', false_iff, true_and, false_and, false_or, not_true_eq_false,
        not_false_eq_true, true_implies, false_implies]

theorem grp_agree_of_eq_off {A B E N : Set TwoTorus} (hN : volume N = 0)
    (h : ∀ z ∈ E, z ∉ N → (z ∈ A ↔ z ∈ B)) : AgreeOn A B E := by
  refine measure_mono_null (fun z hz => ?_) hN
  by_contra hzN
  have := h z hz.2 hzN
  rcases mem_symmDiff.1 hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (this.1 h1)
  · exact h2 (this.2 h1)

/-- The ridge `x₂ = kh + h/2` of `G_k` is a null set. -/
theorem grp_ridge_null {x₀ S h a : ℝ} (k : ℕ) (hh : 0 ≤ h) (ha : 0 ≤ a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) :
    volume {z | z ∈ rect (x₀ + a) (k * h) (S - 2 * a) h ∧ rep z.2 = k * h + h / 2} = 0 := by
  have hk0 : (0 : ℝ) ≤ k * h := mul_nonneg (Nat.cast_nonneg k) hh
  refine measure_mono_null (t := (fun p : ℝ × ℝ => pt p.1 p.2) ''
    ({p : ℝ × ℝ | p.2 = k * h + h / 2} ∩ slideBox (x₀ + a) (k * h) (S - 2 * a) h)) ?_ ?_
  · rintro _ ⟨⟨p, hp, rfl⟩, hv⟩
    have e2 : rep (p.2 : UnitAddCircle) = p.2 :=
      grp_rep_coe_of (by linarith [hp.2.1]) (by linarith [hp.2.2])
    exact ⟨p, ⟨show p.2 = _ by rw [← e2]; exact hv, hp⟩, rfl⟩
  · refine slide_push (measure_mono_null inter_subset_left ?_) (x₀ + a) (k * h)
      (fun p hp => ⟨⟨hp.2.1.1, by linarith [hp.2.1.2]⟩, ⟨hp.2.2.1, by linarith [hp.2.2.2]⟩⟩)
    refine measure_mono_null (t := univ ×ˢ {(k : ℝ) * h + h / 2})
      (fun p hp => ⟨mem_univ _, hp⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- On `G_k` shrunk by `a` at each end, the image of Lemma 2.4 agrees with `slideRead`, off the
ridge. -/
theorem grp_read_agree {x₀ S h a : ℝ} {k : ℕ} (hh : 0 < h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) (hSa : 2 * a < S) (X : Set TwoTorus) :
    AgreeOn (slideImageS x₀ (k * h) S h a (gShift a k) X) (slideRead (2 * h) a X)
      (rect (x₀ + a) (k * h) (S - 2 * a) h) :=
  grp_agree_of_eq_off (grp_ridge_null k hh.le ha.le hx₀ hS1 hrow) fun _ hz hzN =>
    grp_read_eq hh ha hx₀ hS1 hrow hSa hz fun hv => hzN ⟨hz, hv⟩

/-! ### The pattern after `slide(G)` (tex 337, (3.6)) -/

/-- The pattern (3.5), `{⌊2x₂/H⌋ + ⌊(x₁ - α)/r⌋ even}`, in the coordinates of a segment with left
edge `α`. -/
def middle (H r α : ℝ) : Set TwoTorus := {z | Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - α) / r⌋)}

theorem grp_rep_add_of {w : UnitAddCircle} {s : ℝ} (hs : 0 ≤ s) (h1 : rep w + s < 1) :
    rep (w + (s : UnitAddCircle)) = rep w + s := by
  conv_lhs => rw [← grp_coe_rep w]
  rw [← AddCircle.coe_add]
  exact grp_rep_coe_of (by linarith [(grp_rep_bounds w).1]) h1

theorem grp_slideRead_compl (H a : ℝ) (P : Set TwoTorus) :
    slideRead H a Pᶜ = (slideRead H a P)ᶜ := by
  ext z; by_cases hr : z ∈ rowsR H <;> simp [slideRead, hr]

theorem grp_read_congr {H a : ℝ} {X P E : Set TwoTorus} (h : AgreeOn X P E) :
    AgreeOn (slideRead H a X) (slideRead H a P) (slideRead H a E) := by
  refine measure_mono_null (t := (fun z => z + pt (-a) 0) ⁻¹' ((X ∆ P) ∩ E) ∪
    (fun z => z + pt a 0) ⁻¹' ((X ∆ P) ∩ E)) (fun z hz => ?_)
    (measure_union_null (grp_trans_null h _) (grp_trans_null h _))
  have hz' := hz
  simp only [slideRead, mem_inter_iff, mem_symmDiff, mem_setOf_eq] at hz'
  by_cases hr : z ∈ rowsR H
  · left
    show z + pt (-a) 0 ∈ (X ∆ P) ∩ E
    rw [grp_pt_neg, mem_inter_iff, mem_symmDiff]
    simp only [hr, not_true_eq_false, true_implies, false_implies, and_true] at hz'
    tauto
  · right
    show z + pt a 0 ∈ (X ∆ P) ∩ E
    rw [mem_inter_iff, mem_symmDiff]
    simp only [hr, not_false_eq_true, true_implies, false_implies, true_and] at hz'
    tauto

/-- Read in (3.5), the set is `C_{h,r}` (tex 337): with `H = 2h` and `r = 2a`. -/
theorem grp_read_middle_iff {x₀ S h a α : ℝ} {k : ℕ} (hh : 0 < h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) (hSa : 2 * a < S) {z : TwoTorus}
    (hz : z ∈ rect (x₀ + a) (k * h) (S - 2 * a) h) (hv : rep z.2 ≠ k * h + h / 2) :
    z ∈ slideRead (2 * h) a (middle (2 * h) (2 * a) α) ↔ z ∈ checker h (2 * a) α := by
  have hk0 : (0 : ℝ) ≤ k * h := by positivity
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := (grp_rect_rep (by linarith) (by linarith) hk0 hrow).1 hz
  have hrows := grp_rows_iff hh k hy0 hy1 hv
  have r1 : rep (z - pt a 0).1 = rep z.1 - a := grp_rep_sub_of (w := z.1) ha.le (by linarith)
  have r2 : rep (z + pt a 0).1 = rep z.1 + a := grp_rep_add_of (w := z.1) ha.le (by linarith)
  have r3 : (z - pt a 0).2 = z.2 := by
    show z.2 - ((0 : ℝ) : UnitAddCircle) = z.2; rw [AddCircle.coe_zero, sub_zero]
  have r4 : (z + pt a 0).2 = z.2 := by
    show z.2 + ((0 : ℝ) : UnitAddCircle) = z.2; rw [AddCircle.coe_zero, add_zero]
  have h2a : (2 : ℝ) * a ≠ 0 := (mul_pos two_pos ha).ne'
  have f1 : ⌊2 * rep z.2 / (2 * h)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    push_cast
    constructor <;> linarith
  have f2 : ⌊2 * rep z.2 / h⌋ = 2 * k + (if rep z.2 < k * h + h / 2 then 0 else 1) := by
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    split_ifs with e
    · push_cast; constructor <;> linarith
    · push_cast; constructor <;> linarith
  have e1 : (rep z.1 + a - α) / (2 * a) = (rep z.1 - α) / (2 * a) + 1 / 2 := by
    rw [div_add_div _ _ h2a (by norm_num), div_eq_div_iff h2a (by positivity)]; ring
  have e2 : (rep z.1 - a - α) / (2 * a) = (rep z.1 + a - α) / (2 * a) - 1 := by
    rw [div_sub_one h2a, div_eq_div_iff h2a h2a]; ring
  have fp : ⌊(rep z.1 + a - α) / (2 * a)⌋ = ⌊(rep z.1 - α) / (2 * a) + 1 / 2⌋ := by rw [e1]
  have fm : ⌊(rep z.1 - a - α) / (2 * a)⌋ = ⌊(rep z.1 - α) / (2 * a) + 1 / 2⌋ - 1 := by
    rw [e2, Int.floor_sub_one, fp]
  unfold slideRead middle checker
  simp only [mem_setOf_eq, r1, r2, r3, r4, f1, f2, fp, fm, hrows]
  generalize ⌊(rep z.1 - α) / (2 * a) + 1 / 2⌋ = F
  have o1 : ¬ Odd (2 * (k : ℤ)) := Int.not_odd_iff_even.2 (even_two_mul _)
  have o2 : ¬ Even F ↔ Odd F := Int.not_even_iff_odd
  rcases lt_or_gt_of_ne hv with e | e
  · have e' : ¬ (k * h + h / 2 < rep z.2) := not_lt.2 e.le
    by_cases hk : Even k <;> simp [Int.even_add, Int.even_coe_nat, hk, e, e'] <;> tauto
  · have e' : ¬ (rep z.2 < k * h + h / 2) := not_lt.2 e.le
    by_cases hk : Even k <;> simp [Int.even_add, Int.even_coe_nat, hk, e, e'] <;> tauto

theorem grp_middle_agree {x₀ S h a α : ℝ} {k : ℕ} (hh : 0 < h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) (hSa : 2 * a < S) {X E : Set TwoTorus}
    (hXE : AgreeOn X (middle (2 * h) (2 * a) α) E) :
    AgreeOn (slideRead (2 * h) a X) (checker h (2 * a) α)
      (rect (x₀ + a) (k * h) (S - 2 * a) h ∩ slideRead (2 * h) a E) :=
  grp_agree_trans (grp_agree_mono inter_subset_right (grp_read_congr hXE))
    (grp_agree_of_eq_off (grp_ridge_null k hh.le ha.le hx₀ hS1 hrow) fun _ hz hzN =>
      grp_read_middle_iff hh ha hx₀ hS1 hrow hSa hz.1 fun hv => hzN ⟨hz.1, hv⟩)

theorem grp_middle_agree_compl {x₀ S h a α : ℝ} {k : ℕ} (hh : 0 < h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hS1 : x₀ + S ≤ 1) (hrow : (k : ℝ) * h + h ≤ 1) (hSa : 2 * a < S) {X E : Set TwoTorus}
    (hXE : AgreeOn X (middle (2 * h) (2 * a) α)ᶜ E) :
    AgreeOn (slideRead (2 * h) a X) (checker h (2 * a) α)ᶜ
      (rect (x₀ + a) (k * h) (S - 2 * a) h ∩ slideRead (2 * h) a E) := by
  refine grp_agree_trans (grp_agree_mono inter_subset_right (grp_read_congr hXE)) ?_
  rw [grp_slideRead_compl]
  exact grp_agree_of_eq_off (grp_ridge_null k hh.le ha.le hx₀ hS1 hrow) fun _ hz hzN =>
    not_congr (grp_read_middle_iff hh ha hx₀ hS1 hrow hSa hz.1 fun hv => hzN ⟨hz.1, hv⟩)

/-! ### The cost and the assembly -/

theorem group_cost (x₀ S h a : ℝ) (n : ℕ) :
    totalCost (slideGroup x₀ S h a n) = n * (a * S + h ^ 2) := by
  induction n with
  | zero => simp [totalCost, slideGroup]
  | succ n ih =>
    rw [show totalCost (slideGroup x₀ S h a (n + 1)) =
        totalCost (slideGroup x₀ S h a n) + (a * S + h ^ 2) by
      simp [totalCost, slideGroup, List.range_succ, gMove, Move.cost], ih]
    push_cast; ring

/-- **The effect of `slide(G)`** (Section 3.4, tex 325-341). Notation: `H = 2h`, `ρ = 4a`,
`r = 2a`, `a = ρ/4 = h/(2m)`, `M = 2/H = 1/h` rectangles `G_k = rect x₀ (k h) S h`, and
`slide(G) = slideGroup x₀ S h a M` (`slide_a(G_k)` for even `k`, its inverse for odd `k`).
Assume that `X` contains or misses each end rectangle of width `3a/2` of every `G_k` (`EndsOK`;
tex 329 derives this from (3.5)). Then:
1. the moves are valid and cost at most `S/m + H` (tex 329);
2. on `G_k` shrunk by `a` at each end, up to a null set, the image of `X` is `X` read at
   `z + (a, 0)` on `ℒ` and at `z - (a, 0)` on `ℛ = rowsR H` (`slideRead`);
3. if `X` agrees with the pattern (3.5) with origin `α` (`middle H r α`) on a set `E`, the image
   agrees with `C_{h,r}` translated to `α` (`checker h r α`) on the part of the shrunk `G_k` that
   is read in `E` (`slideRead H a E`, which moves a column at `ir` to `ir - a` on `ℒ` and to
   `ir + a` on `ℛ`, (3.6)); and with its complement if `X` agrees with the complement of (3.5). -/
theorem slide_group {x₀ S h a m : ℝ} {M : ℕ} (hM : (M : ℝ) * h = 1) (hm : 1 ≤ m)
    (ham : 2 * m * a = h) (ha : 0 < a) (hx₀ : 0 ≤ x₀) (hS1 : x₀ + S ≤ 1) (hSa : 4 * a ≤ S)
    (X : Set TwoTorus) (hX : ∀ k < M, EndsOK x₀ (k * h) S h a X) :
    (∀ μ ∈ slideGroup x₀ S h a M, μ.Valid) ∧
    totalCost (slideGroup x₀ S h a M) = M * (a * S + h ^ 2) ∧
    totalCost (slideGroup x₀ S h a M) ≤ S / m + 2 * h ∧
    ∀ k < M,
      AgreeOn (compose (slideGroup x₀ S h a M) '' X) (slideRead (2 * h) a X)
        (rect (x₀ + a) (k * h) (S - 2 * a) h) ∧
      (∀ α E, AgreeOn X (middle (2 * h) (2 * a) α) E →
        AgreeOn (compose (slideGroup x₀ S h a M) '' X) (checker h (2 * a) α)
          (rect (x₀ + a) (k * h) (S - 2 * a) h ∩ slideRead (2 * h) a E)) ∧
      (∀ α E, AgreeOn X (middle (2 * h) (2 * a) α)ᶜ E →
        AgreeOn (compose (slideGroup x₀ S h a M) '' X) (checker h (2 * a) α)ᶜ
          (rect (x₀ + a) (k * h) (S - 2 * a) h ∩ slideRead (2 * h) a E)) := by
  have hma : a ≤ m * a := le_mul_of_one_le_left ha.le hm
  have hh : 0 < h := by linarith
  have hah : a ≤ h := by linarith
  have hrow : ∀ j < M, (j : ℝ) * h + h ≤ 1 := fun j hj => by
    have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_right this hh.le
    linarith
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with e | e
    · rw [e] at hM; simp at hM
    · exact e
  have hh1 : h ≤ 1 := by have := hrow 0 hM0; simp at this; linarith
  have hk1 : ∀ k < M, AgreeOn (compose (slideGroup x₀ S h a M) '' X) (slideRead (2 * h) a X)
      (rect (x₀ + a) (k * h) (S - 2 * a) h) := fun k hk => by
    have h1 := grp_group_agree hM hx₀ hS1 ha hah (by linarith) hX M le_rfl k hk
    rw [if_pos hk] at h1
    exact grp_agree_trans (grp_agree_mono (grp_rect_mono (by linarith) (by linarith) le_rfl le_rfl) h1)
      (grp_read_agree hh ha hx₀ hS1 (hrow k hk) (by linarith) X)
  refine ⟨?_, group_cost x₀ S h a M, ?_, fun k hk => ⟨hk1 k hk, fun α E hXE => ?_,
    fun α E hXE => ?_⟩⟩
  · intro μ hμ
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hμ
    exact ⟨by linarith, by linarith, ha, hah, hh1⟩
  · have ha' : a = h / (2 * m) := eq_div_of_mul_eq (by positivity) (by linarith)
    rw [group_cost, show (M : ℝ) * (a * S + h ^ 2) = (M * h) * (S / (2 * m) + h) by
      rw [ha']; ring, hM, one_mul]
    have e : S / (2 * m) = S / m / 2 := by ring
    have : 0 ≤ S / m := div_nonneg (by linarith) (by linarith)
    linarith
  · exact grp_agree_trans (grp_agree_mono inter_subset_left (hk1 k hk))
      (grp_middle_agree hh ha hx₀ hS1 (hrow k hk) (by linarith) hXE)
  · exact grp_agree_trans (grp_agree_mono inter_subset_left (hk1 k hk))
      (grp_middle_agree_compl hh ha hx₀ hS1 (hrow k hk) (by linarith) hXE)

end TwoThirds
