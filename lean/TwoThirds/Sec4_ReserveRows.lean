import TwoThirds.Edge7
import TwoThirds.Sec4_GroupPattern

/-!
# The row exchanges that prepare a pair of reserves

Exchange the rows of height `g` on which the left reserve has the wrong color for
`A_{2g}`. Each exchange is an application of Lemma 2.1 to two squares. There are at
most `1/g` such pairs, so the cost is bounded by twenty times the horizontal distance.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem Sec4_selected_rows {s : ℝ} {N : ℕ} (hs : 0 < s) (hN : (N : ℝ) * s = 1)
    (bad : ℕ → Bool) :
    let ys := ((List.range N).filter bad).map fun j : ℕ => (j : ℝ) * s
    ys.length ≤ N ∧ (∀ y ∈ ys, 0 ≤ y ∧ y + s ≤ 1) ∧
      ys.Pairwise (fun y y' => y + s ≤ y' ∨ y' + s ≤ y) := by
  intro ys
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ys]
    rw [List.length_map]
    simpa only [List.length_range] using List.length_filter_le bad (List.range N)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast List.mem_range.mp (List.mem_filter.mp hj).1
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hs.le, by
      linarith [mul_le_mul_of_nonneg_right hjN hs.le]⟩
  · dsimp [ys]
    rw [List.pairwise_map]
    apply (List.pairwise_lt_range.filter bad).imp
    intro j j' hh
    have hj : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hh
    exact Or.inl (by linarith [mul_le_mul_of_nonneg_right hj hs.le])

theorem Sec4_selected_rect_iff {s x : ℝ} {N j : ℕ} (hs : 0 < s) (hN : (N : ℝ) * s = 1)
    (hx : 0 ≤ x) (hx₁ : x + s ≤ 1) (bad : ℕ → Bool) {w : TwoTorus}
    (hw₁ : x < rep w.1) (hw₂ : rep w.1 < x + s) (hj : j < N)
    (hj₁ : j * s < rep w.2) (hj₂ : rep w.2 < j * s + s) :
    w ∈ ⋃ y ∈ (((List.range N).filter bad).map fun l : ℕ => (l : ℝ) * s), rect x y s s ↔ bad j := by
  constructor
  · intro h
    obtain ⟨y, hy, hw⟩ := mem_iUnion₂.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hl, hb⟩ := List.mem_filter.mp hl
    have hlN : (l : ℝ) + 1 ≤ N := by exact_mod_cast List.mem_range.mp hl
    have hl₀ : 0 ≤ (l : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs.le
    have hl₁ : (l : ℝ) * s + s ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hlN hs.le]
    have ⟨_, hw₁', hw₂'⟩ := (Edge_mem_rect_box hx hx₁ hl₀ hl₁ w).mp hw
    obtain rfl := Edge_nat_eq_of_box hs hj₁ hj₂ hw₁' hw₂'
    exact hb
  · intro hb
    refine mem_iUnion₂.mpr ⟨j * s, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, hb⟩, rfl⟩, ?_⟩
    rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
    exact pt_mem_rect hw₁ hw₂ hj₁ hj₂

private theorem Sec4_selected_rect_subset (ys : List ℝ) (x s : ℝ) :
    (⋃ y ∈ ys, rect x y s s) ⊆ column x (x + s) := by
  intro w hw
  obtain ⟨_, _, hw⟩ := mem_iUnion₂.mp hw
  obtain ⟨u, v, hu, _, rfl⟩ := exists_of_mem_rect hw
  exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩

/-- Prepare the two reserves with opposite colors in the rows of height `s`.
The final local shift of the right reserve is a separate step. -/
theorem Sec4_exchangeReserveRows (h21 : lemma_2_1_statement) {x s d : ℝ} {N m : ℕ}
    (hs : 0 < s) (hN : (N : ℝ) * s = 1) (hm : 0 < m) (hsd : s ≤ d)
    (hx : 0 ≤ x) (hxd : x + d + s ≤ 1) (flip : Bool) (Y : Set TwoTorus)
    (hL : AgreeOn Y (Sec4_orient flip (stripes (2 * (m : ℝ) * s))) (column x (x + s)))
    (hR : AgreeOn Y (Sec4_orient flip (stripes (2 * (m : ℝ) * s)))ᶜ (column (x + d) (x + d + s))) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 20 * d ∧
      (∀ z ∉ column x (x + d + s), compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * s)) (column x (x + s)) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * s))ᶜ (column (x + d) (x + d + s)) ∧
      AgreeOn (compose ms '' Y) Y (column x (x + s) ∪ column (x + d) (x + d + s))ᶜ := by
  classical
  let color : ℕ → Prop := fun j => if flip then j / m % 2 ≠ 0 else j / m % 2 = 0
  let bad : ℕ → Bool := fun j => decide (¬ (color j ↔ j % 2 = 0))
  let ys := ((List.range N).filter bad).map fun j : ℕ => (j : ℝ) * s
  let L := column x (x + s)
  let R := column (x + d) (x + d + s)
  let EL := ⋃ y ∈ ys, rect x y s s
  let ER := ⋃ y ∈ ys, rect (x + d) y s s
  let P := Sec4_orient flip (stripes (2 * (m : ℝ) * s))
  let M := {w | exchange EL ER (pt d 0) w ∈ Y}
  obtain ⟨hcnt, hys, hp⟩ := Sec4_selected_rows hs hN bad
  obtain ⟨ms, hv, hc, hf, himg⟩ := Edge_exchange_image h21 hs hsd hx hxd ys hys hp
  have hM := himg Y
  have hEL : EL ⊆ L := Sec4_selected_rect_subset ys x s
  have hER : ER ⊆ R := Sec4_selected_rect_subset ys (x + d) s
  have hcost : totalCost ms ≤ 20 * d := by
    have hcnt' : (ys.length : ℝ) ≤ N := by exact_mod_cast hcnt
    have hd : 0 ≤ d := hs.le.trans hsd
    have hh := mul_le_mul_of_nonneg_right hcnt' (show 0 ≤ 20 * s * d by positivity)
    calc totalCost ms ≤ (N : ℝ) * (20 * s * d) := hc.trans hh
      _ = 20 * d := by linear_combination (20 * d) * hN
  have hfix : ∀ z ∉ column x (x + d + s), compose ms z = z := by
    intro z hz
    apply hf
    intro y _ hrect
    obtain ⟨u, v, hu, _, rfl⟩ := exists_of_mem_closedRect hrect
    exact hz ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
  let F : Set UnitAddCircle :=
    {(x : UnitAddCircle), ((x + s : ℝ) : UnitAddCircle),
      ((x + d : ℝ) : UnitAddCircle), ((x + d + s : ℝ) : UnitAddCircle)}
  let G : Set UnitAddCircle := (fun j : ℕ => ((j * s : ℝ) : UnitAddCircle)) '' Iic N
  have hlines : ∀ᵐ z : TwoTorus, z.1 ∉ F ∧ z.2 ∉ G := by
    rw [ae_iff]
    exact measure_mono_null (fun z hz => by
      change z.1 ∈ F ∨ z.2 ∈ G
      simpa only [mem_setOf_eq, not_and_or, not_not] using hz)
      (volume_lines (F := F) (G := G) (by simp [F]) ((finite_Iic _).image _))
  have haa := Edge_ae_of_agree hL
  have hab := Edge_ae_of_agree hR
  have hreadR := Edge_ae_add (pt d 0) hab
  have hreadL := Edge_ae_add (-pt d 0) haa
  have hmodel : AgreeOn M (stripes (2 * s)) L ∧ AgreeOn M (stripes (2 * s))ᶜ R := by
    have hmaster : ∀ᵐ z : TwoTorus,
        (z ∈ L → (z ∈ M ↔ z ∈ stripes (2 * s))) ∧
        (z ∈ R → (z ∈ M ↔ z ∈ (stripes (2 * s))ᶜ)) := by
      filter_upwards [hlines, haa, hab, hreadR, hreadL] with z hz hza hzb hzr hzl
      have ne0 : z.1 ≠ (x : UnitAddCircle) := fun h => hz.1 (by simp [F, h])
      have ne1 : z.1 ≠ ((x + s : ℝ) : UnitAddCircle) := fun h => hz.1 (by simp [F, h])
      have ne2 : z.1 ≠ ((x + d : ℝ) : UnitAddCircle) := fun h => hz.1 (by simp [F, h])
      have ne3 : z.1 ≠ ((x + d + s : ℝ) : UnitAddCircle) := fun h => hz.1 (by simp [F, h])
      obtain ⟨j, hj, hj₁, hj₂⟩ := Edge_exists_cell s (rep z.2) hs N (rep_mem _).1
        (by linarith [(rep_mem z.2).2]) fun j hj he => hz.2 ⟨j, hj, by
          change ((j * s : ℝ) : UnitAddCircle) = z.2
          rw [← he, coe_rep]⟩
      have hrow (w : TwoTorus) (hw : w.2 = z.2) : w ∈ P ↔ color j := by
        have h := Edge_stripes_band hs j m hm w (by simpa only [hw] using hj₁) (by simpa only [hw] using hj₂)
        cases flip <;> simp [P, Sec4_orient, color, h]
      have htarget : z ∈ stripes (2 * s) ↔ j % 2 = 0 := by
        simpa using Edge_stripes_band hs j 1 one_pos z hj₁ hj₂
      have hxS : x + s ≤ 1 := by linarith
      have hxd0 : 0 ≤ x + d := by linarith
      constructor
      · intro hzL
        obtain ⟨hl, hr⟩ := Edge_col_rep hx hxS hzL ne0 ne1
        have hNB : z ∉ ER := fun h =>
          Edge_not_mem_column hxd0 hxd (Or.inl ⟨by linarith, by linarith⟩) (hER h)
        have hriff := Sec4_selected_rect_iff hs hN hx hxS bad hl hr hj hj₁ hj₂
        change exchange EL ER (pt d 0) z ∈ Y ↔ z ∈ stripes (2 * s)
        rw [htarget]
        by_cases hb : color j ↔ j % 2 = 0
        · have hno : z ∉ EL := fun h => by simpa [bad, hb] using hriff.mp h
          simp only [exchange, if_neg hno, if_neg hNB]
          exact (hza hzL).trans ((hrow z rfl).trans hb)
        · have hyes : z ∈ EL := hriff.mpr (by simp [bad, hb])
          rw [exchange, if_pos hyes]
          have hh : z + pt d 0 ∈ R := by
            obtain ⟨u, hu, he⟩ := hzL
            exact ⟨u + d, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
              by rw [AddCircle.coe_add, he]; rfl⟩
          rw [hzr hh, mem_compl_iff, hrow _ (by simp [pt])]
          exact not_iff.mp hb
      · intro hzR
        obtain ⟨hl, hr⟩ := Edge_col_rep hxd0 hxd hzR ne2 ne3
        have hNA : z ∉ EL := fun h => Edge_not_mem_column hx hxS (Or.inr (by linarith)) (hEL h)
        have hriff := Sec4_selected_rect_iff hs hN hxd0 hxd bad hl hr hj hj₁ hj₂
        change exchange EL ER (pt d 0) z ∈ Y ↔ z ∈ (stripes (2 * s))ᶜ
        rw [mem_compl_iff, htarget]
        by_cases hb : color j ↔ j % 2 = 0
        · have hno : z ∉ ER := fun h => by simpa [bad, hb] using hriff.mp h
          simp only [exchange, if_neg hNA, if_neg hno]
          rw [hzb hzR, mem_compl_iff, hrow z rfl]
          exact not_congr hb
        · have hyes : z ∈ ER := hriff.mpr (by simp [bad, hb])
          rw [exchange, if_neg hNA, if_pos hyes, sub_eq_add_neg]
          have hh : z + -pt d 0 ∈ L := by
            obtain ⟨u, hu, he⟩ := hzR
            exact ⟨u - d, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
              by rw [AddCircle.coe_sub, he]; rfl⟩
          rw [hzl hh, hrow _ (by simp [pt])]
          exact (not_iff.mp (fun h => hb h.symm)).symm
    exact ⟨Edge_agree_of_ae (hmaster.mono fun _ h => h.1),
      Edge_agree_of_ae (hmaster.mono fun _ h => h.2)⟩
  refine ⟨ms, hv, hcost, hfix, Edge_agree_trans (grp_agree_mono (subset_univ _) hM) hmodel.1,
    Edge_agree_trans (grp_agree_mono (subset_univ _) hM) hmodel.2, ?_⟩
  refine Edge_agree_trans (grp_agree_mono (subset_univ _) hM) (grp_agree_of_eq fun z hz => ?_)
  change exchange EL ER (pt d 0) z ∈ Y ↔ z ∈ Y
  have hl : z ∉ EL := fun h => hz (Or.inl (hEL h))
  have hr : z ∉ ER := fun h => hz (Or.inr (hER h))
  simp [exchange, hl, hr]

end TwoThirds
