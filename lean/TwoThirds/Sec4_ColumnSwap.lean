import TwoThirds.Sec4_ReserveRows
import TwoThirds.Sec4_Exterior

/-!
# Exchanging full columns at a reserve scale

A column of width `s` with integral reciprocal is split into squares of side `s`.
Exchanging each pair of squares gives the full-column exchange used to place a
finished reserve next to the center. The intervening columns are restored.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Sec4_swap_full_columns (h21 : lemma_2_1_statement) {x s d : ℝ} {N : ℕ}
    (hs : 0 < s) (hN : (N : ℝ) * s = 1) (hsd : s ≤ d)
    (hx : 0 ≤ x) (hxd : x + d + s ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 20 * d ∧
      Sec4_Exterior x (x + d + s) 0 ms ∧
      ∀ Y : Set TwoTorus,
        AgreeOn (compose ms '' Y) {w | swapColumns univ x (x + d) s w ∈ Y} univ := by
  let bad : ℕ → Bool := fun _ => true
  let ys := (List.range N).map fun j : ℕ => (j : ℝ) * s
  obtain ⟨hcnt, hys, hp⟩ := Sec4_selected_rows hs hN bad
  have he : ((List.range N).filter bad).map (fun j : ℕ => (j : ℝ) * s) = ys := by
    simp [ys, bad]
  rw [he] at hcnt hys hp
  obtain ⟨ms, hv, hc, hf, ha⟩ := Edge_exchange_image h21 hs hsd hx hxd ys hys hp
  have hcnt' : (ys.length : ℝ) ≤ N := by exact_mod_cast hcnt
  have hd : 0 ≤ d := hs.le.trans hsd
  have hcost : totalCost ms ≤ 20 * d := by
    calc totalCost ms ≤ (N : ℝ) * (20 * s * d) :=
        hc.trans (mul_le_mul_of_nonneg_right hcnt' (by positivity))
      _ = 20 * d := by linear_combination (20 * d) * hN
  have hfix : ∀ z ∉ column x (x + d + s), compose ms z = z := by
    intro z hz
    apply hf
    intro y _ hz'
    obtain ⟨u, v, hu, _, rfl⟩ := exists_of_mem_closedRect hz'
    exact hz ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
  let G : Set UnitAddCircle := (fun j : ℕ => ((j * s : ℝ) : UnitAddCircle)) '' Iic N
  have hlines : ∀ᵐ z : TwoTorus, z.2 ∉ G := by
    rw [ae_iff]
    refine measure_mono_null ?_
      (volume_lines (F := ∅) (G := G) finite_empty ((finite_Iic _).image _))
    intro z hz
    exact Or.inr (by simpa only [mem_setOf_eq, not_not] using hz)
  refine ⟨ms, fun μ hμ => (hv μ hμ).2, hcost, Sec4_Exterior.of_fix hx hxd hfix, ?_⟩
  intro Y
  apply Edge_agree_trans (ha Y)
  apply Edge_agree_of_ae
  filter_upwards [hlines] with w hw _
  obtain ⟨j, hj, hj₁, hj₂⟩ := Edge_exists_cell s (rep w.2) hs N (rep_mem _).1
    (by linarith [(rep_mem w.2).2]) fun j hj he => hw ⟨j, hj, by
      change ((j * s : ℝ) : UnitAddCircle) = w.2
      rw [← he, coe_rep]⟩
  have hrect (a : ℝ) (ha : 0 ≤ a) (has : a + s ≤ 1) :
      w ∈ (⋃ y ∈ ys, rect a y s s) ↔ a < rep w.1 ∧ rep w.1 < a + s := by
    constructor
    · intro h
      obtain ⟨y, hy, hw⟩ := mem_iUnion₂.mp h
      exact ((Edge_mem_rect_box ha has (hys y hy).1 (hys y hy).2 w).mp hw).1
    · intro h
      rw [← he]
      exact (Sec4_selected_rect_iff hs hN ha has bad h.1 h.2 hj hj₁ hj₂).mpr (by simp [bad])
  have hL := hrect x hx (by linarith)
  have hR := hrect (x + d) (by linarith) hxd
  classical
  have heq : exchange (⋃ y ∈ ys, rect x y s s) (⋃ y ∈ ys, rect (x + d) y s s) (pt d 0) w =
      swapColumns univ x (x + d) s w := by
    unfold exchange swapColumns
    rw [hL, hR]
    simp only [mem_univ, true_and, add_sub_cancel_left]
    split_ifs
    · exact Prod.ext rfl (by simp [pt])
    · exact Prod.ext rfl (by simp [pt])
    · rfl
  exact Iff.of_eq (congrArg (fun z => z ∈ Y) heq)

end TwoThirds
