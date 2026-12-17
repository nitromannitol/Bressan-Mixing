import TwoThirds.Edge14

/-! # Lemma 3.1, Step 2: agreement through the exchanges of one value of `a` (tex 288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

/-- Agreement is pulled back by a map that sends `E` into `E'` (a.e.) and keeps `Z` there. -/
theorem Edge_agree_map {f : TwoTorus → TwoTorus}
    (hf : ∀ N : Set TwoTorus, volume N = 0 → volume (f ⁻¹' N) = 0) {Y Z E E' : Set TwoTorus}
    (hY : AgreeOn Y Z E') (hE : ∀ᵐ w, w ∈ E → f w ∈ E' ∧ (f w ∈ Z ↔ w ∈ Z)) :
    AgreeOn {w | f w ∈ Y} Z E := by
  rw [ae_iff] at hE
  refine measure_mono_null (fun w hw => ?_) (measure_union_null (hf _ hY) hE)
  by_cases h : w ∈ E → f w ∈ E' ∧ (f w ∈ Z ↔ w ∈ Z)
  · obtain ⟨h1, h2⟩ := h hw.2
    left
    show f w ∈ (Y ∆ Z) ∩ E'
    refine ⟨?_, h1⟩
    have h3 := hw.1
    rw [mem_symmDiff] at h3 ⊢
    simp only [mem_setOf_eq] at h3
    rw [← h2] at h3
    exact h3
  · exact Or.inr h

/-- A map that fixes `E` a.e. keeps agreement on `E`. -/
theorem Edge_agree_fix {f : TwoTorus → TwoTorus}
    (hf : ∀ N : Set TwoTorus, volume N = 0 → volume (f ⁻¹' N) = 0) {Y Z E : Set TwoTorus}
    (hY : AgreeOn Y Z E) (hE : ∀ᵐ w, w ∈ E → f w = w) : AgreeOn {w | f w ∈ Y} Z E :=
  Edge_agree_map hf hY (hE.mono fun w h hw => by rw [h hw]; exact ⟨hw, Iff.rfl⟩)

/-- A.e. point avoids finitely many vertical and horizontal lines. -/
theorem Edge_ae_ne2 (Sx Sy : Finset ℝ) :
    ∀ᵐ w : TwoTorus, (∀ x ∈ Sx, w.1 ≠ (x : UnitAddCircle)) ∧ (∀ y ∈ Sy, w.2 ≠ (y : UnitAddCircle)) := by
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) (volume_lines
    (F := (fun x : ℝ => (x : UnitAddCircle)) '' (Sx : Set ℝ))
    (G := (fun x : ℝ => (x : UnitAddCircle)) '' (Sy : Set ℝ))
    (Sx.finite_toSet.image _) (Sy.finite_toSet.image _))
  have hw' : ¬ ((∀ x ∈ Sx, w.1 ≠ (x : UnitAddCircle)) ∧ (∀ y ∈ Sy, w.2 ≠ (y : UnitAddCircle))) := hw
  by_cases h1 : ∀ x ∈ Sx, w.1 ≠ (x : UnitAddCircle)
  · have h2 : ¬ ∀ y ∈ Sy, w.2 ≠ (y : UnitAddCircle) := fun h2 => hw' ⟨h1, h2⟩
    push_neg at h2
    obtain ⟨y, hy, e⟩ := h2
    exact Or.inr ⟨y, hy, e.symm⟩
  · push_neg at h1
    obtain ⟨x, hx, e⟩ := h1
    exact Or.inl ⟨x, hx, e.symm⟩

theorem Edge_stripes_addx (h X : ℝ) (w : TwoTorus) : w + pt X 0 ∈ stripes h ↔ w ∈ stripes h := by
  have e : (w + pt X 0).2 = w.2 := by simp [pt]
  rw [mem_stripes_iff, mem_stripes_iff, e]

/-! ## The squares next to the left arm (tex 288, first sentence) -/

/-- The exchange of `Edge_swap_image` with `u = r`, `p = M₁ r`, `A = M₁ - 1`, at `x₀ = a_L - 2p + r`
(the reserved column of `a`, `Σ_{a' < a} p_{a'} = p - r` to the left of the arm `a_L`), in the
squares of side `2p` at the heights `iD`: the squares `[x₀, x₀ + p] × [iD, iD + p]` prepared
before give the squares `[a_L - p, a_L] × [iD, iD + p]` prepared after. -/
theorem Edge_swap1_prep {Y : Set TwoTorus} {e r p aL D S : ℝ} {A M1 c : ℕ} (hr : 0 < r)
    (hp : p = M1 * r) (hA : (A : ℝ) = M1 - 1) (hs0 : 0 ≤ aL - 2 * p + r) (haL : aL + r ≤ 1)
    (hS : S = 2 * p) (hD : 2 * p ≤ D) (hc : (c : ℝ) * D ≤ 1)
    (hY : ∀ i < c, AgreeOn Y (stripes e) (rect (aL - 2 * p + r) (i * D) p p)) :
    ∀ i < c, AgreeOn {w | exchange (column (aL - 2 * p + r) (aL - 2 * p + r + A * r) ∩
        Edge_band (aL - 2 * p + r) S D c) (column (aL - 2 * p + r + M1 * r)
        (aL - 2 * p + r + M1 * r + A * r) ∩ Edge_band (aL - 2 * p + r) S D c) (pt (M1 * r) 0) w ∈ Y}
      (stripes e) (rect (aL - p) (i * D) p p) := by
  intro i hi
  have hM1 : (1 : ℝ) ≤ M1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hrp : r ≤ p := by rw [hp]; nlinarith
  have hAr : (A : ℝ) * r = p - r := by rw [hA, hp]; ring
  have hMr : (M1 : ℝ) * r = p := hp.symm
  rw [hAr, hMr]
  have hD0 : 0 < D := by linarith
  have hi1 : (i : ℝ) * D + D ≤ 1 := by
    have h1 : (i : ℝ) + 1 ≤ c := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right h1 hD0.le
    linarith
  have hi0 : 0 ≤ (i : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD0.le
  refine Edge_agree_map (fun N hN => Edge_exchange_null _ hN) (hY i hi) ?_
  filter_upwards [Edge_ae_ne2 {aL - p + r} ∅] with w hw hwE
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := (Edge_mem_rect_box (by linarith) (by linarith) hi0 (by linarith)
    w).1 hwE
  have hw' : w = pt (rep w.1) (rep w.2) := by simp [pt, coe_rep]
  have hband : w ∈ Edge_band (aL - 2 * p + r) S D c := mem_iUnion₂.2 ⟨i, hi, by
    rw [hS, hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)⟩
  have hne : rep w.1 ≠ aL - p + r := fun h => hw.1 (aL - p + r) (by simp) (by rw [← h, coe_rep])
  have n1 : w ∉ column (aL - 2 * p + r) (aL - 2 * p + r + (p - r)) ∩
      Edge_band (aL - 2 * p + r) S D c := fun hh =>
    Edge_not_mem_column hs0 (by linarith) (Or.inr (by linarith)) hh.1
  rcases lt_or_gt_of_ne hne with h | h
  · have n2 : w ∉ column (aL - 2 * p + r + p) (aL - 2 * p + r + p + (p - r)) ∩
        Edge_band (aL - 2 * p + r) S D c := fun hh =>
      Edge_not_mem_column (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩) hh.1
    rw [Edge_ex_out n1 n2]
    refine ⟨?_, Iff.rfl⟩
    rw [hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
  · have m2 : w ∈ column (aL - 2 * p + r + p) (aL - 2 * p + r + p + (p - r)) ∩
        Edge_band (aL - 2 * p + r) S D c :=
      ⟨⟨rep w.1, ⟨by linarith, by linarith⟩, coe_rep _⟩, hband⟩
    rw [Edge_ex_mid n1 m2]
    have hin : w ∈ rect (aL - 2 * p + r + p) (i * D) p p := by
      rw [hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨Edge_tr_left hin, ?_⟩
    rw [sub_eq_add_neg, Edge_pt_neg, neg_zero]
    exact Edge_stripes_addx e (-p) w

/-! ## The column of width `b` into the core (tex 288) -/

/-- The exchange of `Edge_swap_image` in squares of side `S` covering the height (`n_r S = 1`)
carries the prepared column `[x₀, x₀ + b]`, `b = Au`, to the column `[P, P + b]`, `P = x₀ + Mu`. -/
theorem Edge_swap2_col {Y : Set TwoTorus} {e x0 u S P b : ℝ} {A M nr : ℕ} (hx0 : 0 ≤ x0)
    (hu : 0 < u) (hb : 0 < b) (hAu : (A : ℝ) * u = b) (hMu : (M : ℝ) * u = P - x0) (hbP : x0 + b ≤ P)
    (hPS : P + b ≤ x0 + S) (hS1 : x0 + S ≤ 1) (hnr : (nr : ℝ) * S = 1)
    (hY : AgreeOn Y (stripes e) (column x0 (x0 + b))) :
    AgreeOn {w | exchange (column x0 (x0 + A * u) ∩ Edge_band x0 S S nr)
        (column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 S S nr) (pt (M * u) 0) w ∈ Y}
      (stripes e) (column P (P + b)) := by
  rw [hAu, hMu, show x0 + (P - x0) = P by ring]
  have hS0 : 0 < S := by linarith
  refine Edge_agree_map (fun N hN => Edge_exchange_null _ hN) hY ?_
  filter_upwards [Edge_ae_ne2 {P, P + b} ((Finset.range (nr + 1)).image fun k : ℕ => (k : ℝ) * S)]
    with w hw hwE
  have cr := Edge_col_rep (by linarith) (by linarith) hwE (hw.1 P (by simp))
    (hw.1 (P + b) (by simp))
  obtain ⟨j, hj, hj1, hj2⟩ := Edge_exists_cell S (rep w.2) hS0 nr (rep_mem _).1
    (by rw [hnr]; exact (rep_mem _).2.le) fun k hk he => hw.2 (k * S)
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩) (by rw [← he, coe_rep])
  have hw' : w = pt (rep w.1) (rep w.2) := by simp [pt, coe_rep]
  have hband : w ∈ Edge_band x0 S S nr := mem_iUnion₂.2 ⟨j, hj, by
    rw [hw']; exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)⟩
  have n1 : w ∉ column x0 (x0 + b) ∩ Edge_band x0 S S nr := fun hh =>
    Edge_not_mem_column hx0 (by linarith) (Or.inr (by linarith)) hh.1
  have m2 : w ∈ column P (P + b) ∩ Edge_band x0 S S nr := ⟨hwE, hband⟩
  rw [Edge_ex_mid n1 m2]
  refine ⟨⟨rep w.1 - (P - x0), ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · simp [pt, AddCircle.coe_sub, coe_rep]
  · rw [sub_eq_add_neg, Edge_pt_neg, neg_zero]
    exact Edge_stripes_addx e (-(P - x0)) w

/-- The exchange of `Edge_swap_image` fixes a.e. every point of a column `[α, β]` that misses the
two exchanged columns. -/
theorem Edge_swap_fix {x0 A1 M1 S D : ℝ} {nr : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hx0 : 0 ≤ x0) (hA : 0 ≤ A1) (hAM : A1 ≤ M1) (hM1 : x0 + M1 + A1 ≤ 1)
    (h1 : β ≤ x0 ∨ x0 + A1 ≤ α) (h2 : β ≤ x0 + M1 ∨ x0 + M1 + A1 ≤ α) :
    ∀ᵐ w, w ∈ column α β → exchange (column x0 (x0 + A1) ∩ Edge_band x0 S D nr)
      (column (x0 + M1) (x0 + M1 + A1) ∩ Edge_band x0 S D nr) (pt M1 0) w = w := by
  filter_upwards [Edge_ae_ne2 {α, β} ∅] with w hw hwE
  have cr := Edge_col_rep hα hβ hwE (hw.1 α (by simp)) (hw.1 β (by simp))
  refine Edge_ex_out (fun hh => ?_) (fun hh => ?_)
  · rcases h1 with h | h
    · exact Edge_not_mem_column hx0 (by linarith) (Or.inl ⟨by linarith, by linarith⟩) hh.1
    · exact Edge_not_mem_column hx0 (by linarith) (Or.inr (by linarith)) hh.1
  · rcases h2 with h | h
    · exact Edge_not_mem_column (by linarith) hM1 (Or.inl ⟨by linarith, by linarith⟩) hh.1
    · exact Edge_not_mem_column (by linarith) hM1 (Or.inr (by linarith)) hh.1

end TwoThirds
