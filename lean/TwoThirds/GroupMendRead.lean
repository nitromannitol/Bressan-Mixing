import TwoThirds.GroupMendSlideEnds

/-!
On each open slide band the image reads horizontally from the indicated source. At the two ends
an outgoing read uses the extension of the same color as the endpoint of the original band.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_agree_ae {X P B : Set TwoTorus} (h : AgreeOn X P B) :
    ∀ᵐ z : TwoTorus, z ∈ B → (z ∈ X ↔ z ∈ P) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz hzB
  have hs : z ∉ X ∆ P := fun hi => hz ⟨hi, hzB⟩
  rw [mem_symmDiff] at hs
  tauto

theorem GroupMend_ae_agree {X P B : Set TwoTorus}
    (h : ∀ᵐ z : TwoTorus, z ∈ B → (z ∈ X ↔ z ∈ P)) : AgreeOn X P B := by
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [h] with z hz hbad
  obtain ⟨hs, hb⟩ := hbad
  have he := hz hb
  rw [mem_symmDiff] at hs
  tauto

/-- Reading the extended pattern along a slide, including its two outgoing end strips. -/
def GroupMend_read (l r H a : ℝ) (flip : Bool) (X : Set TwoTorus) : Set TwoTorus :=
  {z | if z ∈ rowsR H then
    if rep z.1 - a ≤ l then z ∈ Sec4_orient flip (GroupMend_base H)
    else z - pt a 0 ∈ X
  else
    if r ≤ rep z.1 + a then z ∈ Sec4_orient flip (GroupMend_base H)ᶜ
    else z + pt a 0 ∈ X}

theorem GroupMend_read_band {l W h a : ℝ} {j : ℕ} {X : Set TwoTorus} {flip : Bool}
    (hl : 0 ≤ l) (hW : 0 < W) (hh : 0 < h) (ha : 0 < a)
    (hleft : volume (rect l (j * h) (3 * a / 2) h \ X) = 0 ↔ GroupMend_endColor flip false j)
    (hright : volume (rect (l + W - 3 * a / 2) (j * h) (3 * a / 2) h \ X) = 0 ↔
      GroupMend_endColor flip true j)
    {z : TwoTorus} (hrect : z ∈ rect l (j * h) W h)
    (hx0 : l < rep z.1) (hx1 : rep z.1 < l + W)
    (hy0 : (j : ℝ) * h < rep z.2) (hy1 : rep z.2 < (j : ℝ) * h + h)
    (hyc : rep z.2 ≠ (j : ℝ) * h + h / 2) :
    z ∈ slideImageS l (j * h) W h a (gShift a j) X ↔ z ∈ GroupMend_read l (l + W) (2 * h) a flip X := by
  let u := rep (z.1 - (l : UnitAddCircle))
  let v := rep (z.2 - ((j : ℝ) * h : UnitAddCircle))
  have hu : u = rep z.1 - l := grp_rep_sub_of hl hx0
  have hv : v = rep z.2 - (j : ℝ) * h := grp_rep_sub_of (by positivity) hy0
  have hrows := grp_rows_iff hh j hy0 hy1 hyc
  have hbase := GroupMend_base_band (H := 2 * h) (by positivity) (j := j) (z := z)
    (by linarith) (by linarith)
  have hpL : GroupMend_endColor flip false j ↔ z ∈ Sec4_orient flip (GroupMend_base (2 * h)) := by
    cases flip <;> simp [GroupMend_endColor, Sec4_orient, hbase]
  have hpR : GroupMend_endColor flip true j ↔ z ∈ Sec4_orient flip (GroupMend_base (2 * h))ᶜ := by
    cases flip <;> simp [GroupMend_endColor, Sec4_orient, hbase]
  have eplus : slideExt l (j * h) W h a X (u + a) v ↔
      if l + W ≤ rep z.1 + a then z ∈ Sec4_orient flip (GroupMend_base (2 * h))ᶜ
      else z + pt a 0 ∈ X := by
    by_cases hb : l + W ≤ rep z.1 + a
    · rw [if_pos hb, slideExt_ge hW (by rw [hu]; linarith), hright, hpR]
    · rw [if_neg hb, slideExt_mid (by rw [hu]; linarith) (by rw [hu]; linarith), grp_pt_shift]
  have eminus : slideExt l (j * h) W h a X (u - a) v ↔
      if rep z.1 - a ≤ l then z ∈ Sec4_orient flip (GroupMend_base (2 * h))
      else z - pt a 0 ∈ X := by
    by_cases hb : rep z.1 - a ≤ l
    · rw [if_pos hb, slideExt_le hW (by rw [hu]; linarith), hleft, hpL]
    · rw [if_neg hb, slideExt_mid (by rw [hu]; linarith) (by rw [hu]; linarith),
        sub_eq_add_neg u a, grp_pt_shift, grp_pt_neg]
  simp only [slideImageS, mem_setOf_eq, hrect, not_true_eq_false, false_and, false_or, true_and]
  change ((v < h / 2 ∧ slideExt l (j * h) W h a X (u + gShift a j) v) ∨
    (h / 2 < v ∧ slideExt l (j * h) W h a X (u - gShift a j) v)) ↔ _
  simp only [GroupMend_read, mem_setOf_eq]
  rcases lt_or_gt_of_ne hyc with hy | hy <;> by_cases hej : Even j
  · have hl' : v < h / 2 := by rw [hv]; linarith
    have hzR : z ∉ rowsR (2 * h) := fun hzR => hy.not_gt ((hrows.1 hzR).1 hej)
    simpa [gShift, hej, hl', hl'.not_gt, hzR] using eplus
  · have hl' : v < h / 2 := by rw [hv]; linarith
    have hzR : z ∈ rowsR (2 * h) := hrows.2 ⟨fun hf => (hej hf).elim, fun hf => (hy.not_gt hf).elim⟩
    simpa [gShift, hej, hl', hl'.not_gt, hzR, sub_eq_add_neg] using eminus
  · have hl' : h / 2 < v := by rw [hv]; linarith
    have hzR : z ∈ rowsR (2 * h) := hrows.2 ⟨fun _ => hy, fun _ => hej⟩
    simpa [gShift, hej, hl', hl'.not_gt, hzR] using eminus
  · have hl' : h / 2 < v := by rw [hv]; linarith
    have hzR : z ∉ rowsR (2 * h) := fun hzR => hej ((hrows.1 hzR).2 hy)
    simpa [gShift, hej, hl', hl'.not_gt, hzR] using eplus

theorem GroupMend_slide_read {k J t : ℕ} {G : Input} {X : Set TwoTorus} {flip : Bool}
    (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterEdges k J t G flip X)
    (hl : 0 ≤ spanLeft G) (hr : spanRight k t G ≤ 1)
    (hW : Par.rho k t ≤ spanRight k t G - spanLeft G) :
    let l := spanLeft G
    let r := spanRight k t G
    let H := Par.H k t
    let a := Par.rho k t / 4
    (∀ μ ∈ Sec4_slides k t l (r - l), μ.Valid) ∧
      AgreeOn (compose (Sec4_slides k t l (r - l)) '' X) (GroupMend_read l r H a flip X)
        (GroupMend_band l r) := by
  let l := spanLeft G
  let r := spanRight k t G
  let W := r - l
  let H := Par.H k t
  let h := H / 2
  let a := Par.rho k t / 4
  let N := Sec4_slideBands k t
  have he : l + W = r := by dsimp [W]; ring
  have hH : 0 < H := Sec4_H_pos k t
  have hρ := Sec4_rho_pos k t
  have ha : 0 < a := by dsimp [a]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have haH : a ≤ h := by
    have e := Sec4_H_mrho k t
    change H = Par.m k * Par.rho k t at e
    unfold a h
    nlinarith [mul_le_mul_of_nonneg_right (Cost_one_le_m k) hρ.le]
  have hN : (N : ℝ) * h = 1 := Sec4_slideBands_height k t
  have hhW : 3 * a < W := by dsimp [a]; linarith
  have hr' : l + W ≤ 1 := by rw [he]; exact hr
  have hspec := Sec4_slides_spec hl (by rw [he]; exact hr) hW X
      (fun j hj => (GroupMend_slide_endData hG hX hj).2.2)
  refine ⟨hspec.1, ?_⟩
  have hAgree (j : ℕ) (hj : j < N) :=
    grp_group_agree hN hl hr' ha haH hhW
      (fun j hj => (GroupMend_slide_endData hG hX hj).2.2) N le_rfl j hj
  have hb (j : ℕ) : ∀ᵐ z : TwoTorus, j < N → z ∈ rect l (j * h) W h →
      (z ∈ compose (Sec4_slides k t l W) '' X ↔
       z ∈ slideImageS l (j * h) W h a (gShift a j) X) := by
    by_cases hj : j < N
    · have hg := hAgree j hj
      rw [if_pos hj] at hg
      filter_upwards [GroupMend_agree_ae hg] with z hz _ hmem
      exact hz hmem
    · exact .of_forall fun _ hj' _ => (hj hj').elim
  have hgrid : ((2 * N : ℕ) : ℝ) * (h / 2) = 1 := by push_cast; nlinarith
  apply GroupMend_ae_agree
  filter_upwards [ae_all_iff.2 hb, GroupMend_grid_cover (show 0 < h / 2 by positivity) hgrid] with z hz hzg hzspan
  obtain ⟨i, hi0, hi1⟩ := hzg
  let j := i.val / 2
  have hji : j < N := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by simpa only [Nat.mul_comm] using i.isLt)
  have hij : (i : ℝ) = (i.val % 2 : ℕ) + 2 * (j : ℝ) := by
    exact_mod_cast (Nat.mod_add_div i.val 2).symm
  have hiCases : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  have hy0 : (j : ℝ) * h < rep z.2 := by
    rw [hij] at hi0
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i.val % 2)) hh.le]
  have hy1 : rep z.2 < (j : ℝ) * h + h := by
    rw [hij] at hi1
    have hrem : ((i.val % 2 : ℕ) : ℝ) ≤ 1 := by
      have hm := Nat.mod_lt i.val (by norm_num : 0 < 2)
      exact_mod_cast (show i.val % 2 ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hrem hh.le]
  have hyc : rep z.2 ≠ (j : ℝ) * h + h / 2 := by
    rw [hij] at hi0 hi1
    rcases hiCases with he | he <;> rw [he] at hi0 hi1 <;> norm_num at hi0 hi1 <;> linarith
  have htop : (j : ℝ) * h + h ≤ 1 := by
    have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hji
    nlinarith [mul_le_mul_of_nonneg_right hj1 hh.le]
  have hspan1 : rep z.1 < l + W := by rw [he]; exact hzspan.2
  have hmem := (grp_rect_rep hl hr' (by positivity) htop).2 ⟨⟨hzspan.1, hspan1⟩, hy0, hy1⟩
  have hA := hz j hji hmem
  have ⟨hleft, hright, _⟩ := GroupMend_slide_endData hG hX hji
  have hB := GroupMend_read_band hl (by linarith) hh ha hleft hright hmem hzspan.1 hspan1 hy0 hy1 hyc
  have hh' : 2 * h = H := by dsimp [h]; ring
  rw [he, hh'] at hB
  exact hA.trans hB

end TwoThirds
