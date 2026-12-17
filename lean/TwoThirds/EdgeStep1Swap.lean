import TwoThirds.Edge23

/-! # Lemma 3.1, Step 1, repair of tex 274: helpers and the exchange of two adjacent columns.

This file and `EdgeStep1Cols.lean` repair tex 274 of the paper. There the rows of the two columns of
width `4δ` at the right edges of the cores at `c` and `c' = c + ρ` are exchanged by Lemma 2.2(b) in
squares of side `2ρ`. Such squares stick out of `N ∪ gap ∪ N'`, which has width `3ρ/2`, and Lemma
2.2(b) fixes points pointwise only outside its square, while Lemma 3.1 claims that every point left
of `N` is fixed and every point right of `N'` moves down by `3H`.

The repair makes the exchange of rows between the first column and the column `T` of width `4δ` just
left of the second column, by Lemma 2.2(b) in squares of side `ρ`, and then exchanges `T` whole with
the second column, which carries the same pattern. The resulting set and the cost bound are the
same.

This file: the exchange of two adjacent columns of width `A u`, in squares of side `2Au` stacked
vertically (`Edge_swap_image`, Lemma 2.2(a)): it fixes every point outside the two columns, and the
image is the set translated across, almost everywhere. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

theorem Edge_c1_inj {s s' : ℝ} (h : (s : UnitAddCircle) = s') (h1 : s - s' < 1) (h2 : s' - s < 1) :
    s = s' := by
  obtain ⟨n, hn⟩ := coe_eq_coe_iff.1 h
  have a : (n : ℝ) < 1 := by linarith
  have b : (-1 : ℝ) < n := by linarith
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  have : n = 0 := by omega
  rw [this, Int.cast_zero] at hn
  linarith

theorem Edge_c1_colrep {α β r : ℝ} {z : TwoTorus} (hz : z ∈ column α β) (hr : (r : UnitAddCircle) = z.1)
    (h1 : β - r < 1) (h2 : r - α < 1) : α ≤ r ∧ r ≤ β := by
  obtain ⟨s, ⟨hs1, hs2⟩, e⟩ := hz
  have := Edge_c1_inj (e.trans hr.symm) (by linarith) (by linarith)
  subst this
  exact ⟨hs1, hs2⟩

theorem Edge_c1_mem {α β : ℝ} (z : TwoTorus) (h1 : α ≤ rep z.1) (h2 : rep z.1 ≤ β) :
    z ∈ column α β := ⟨rep z.1, ⟨h1, h2⟩, coe_rep _⟩

theorem Edge_c1_nmem {α β : ℝ} {z : TwoTorus} (hα : 0 ≤ α) (hβ : β ≤ 1) (hpos : 0 < rep z.1)
    (h : rep z.1 < α ∨ β < rep z.1) : z ∉ column α β := fun hz => by
  have := Edge_c1_colrep hz (coe_rep z.1) (by linarith) (by linarith [(rep_mem z.1).2])
  rcases h with h | h <;> linarith [this.1, this.2]

theorem Edge_c1_repadd (u : UnitAddCircle) (a : ℝ) (h0 : 0 ≤ rep u + a) (h1 : rep u + a < 1) :
    rep (u + (a : UnitAddCircle)) = rep u + a := by
  have e : u + (a : UnitAddCircle) = ((rep u + a : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_rep]
  rw [e, rep_coe_of_mem ⟨h0, h1⟩]

theorem Edge_c1_snd (a : ℝ) (z : TwoTorus) : (z + pt a 0).2 = z.2 := by
  show z.2 + ((0 : ℝ) : UnitAddCircle) = z.2
  simp

theorem Edge_c1_stripes (a h : ℝ) (z : TwoTorus) : z + pt a 0 ∈ stripes h ↔ z ∈ stripes h := by
  rw [mem_stripes_iff, mem_stripes_iff, Edge_c1_snd]

theorem Edge_c1_X0 {X : Set TwoTorus} {H : ℝ} (hX : X = stripes H ∨ X = (stripes H)ᶜ) (a : ℝ)
    (z : TwoTorus) : z + pt a 0 ∈ X ↔ z ∈ X := by
  rcases hX with rfl | rfl
  · exact Edge_c1_stripes a H z
  · exact (Edge_c1_stripes a H z).not

theorem Edge_ae_up (s : ℝ) {P : TwoTorus → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ w, P (up s w) := by
  have hm : MeasurePreserving (up s) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (s : UnitAddCircle))
  exact hm.quasiMeasurePreserving.ae h

/-! ## The exchange of two adjacent columns -/

/-- The columns `[x, x + Au]` and `[x + Au, x + 2Au]` exchanged by translations, by Lemma 2.2(a) in
the squares of side `2Au = 2^n u` stacked vertically: every point outside `[x, x + 2Au]` is fixed;
a.e., the image is the set moved across on the two columns and the set elsewhere. -/
theorem Edge_swap_cols (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (n A nr : ℕ) (u x : ℝ),
    1 ≤ n → 2 * A = 2 ^ n → 0 < u → 0 ≤ x → x + 2 ^ n * u ≤ 1 → (nr : ℝ) * (2 ^ n * u) = 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) ∧
      (∀ z, z ∉ column x (x + 2 ^ n * u) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus,
        AgreeOn (compose ms '' Y) {w | w + pt (A * u) 0 ∈ Y} (column x (x + A * u)) ∧
        AgreeOn (compose ms '' Y) {w | w + pt (-(A * u)) 0 ∈ Y}
          (column (x + A * u) (x + A * u + A * u)) ∧
        AgreeOn (compose ms '' Y) Y (column x (x + 2 ^ n * u))ᶜ := by
  obtain ⟨C, hC, hP⟩ := Edge_swap_image h22a
  refine ⟨C, hC, fun n A nr u x hn hA hu hx0 hx1 hnr => ?_⟩
  have hS0 : 0 < (2 : ℝ) ^ n * u := by positivity
  have hA' : (2 : ℝ) ^ n = 2 * A := by exact_mod_cast hA.symm
  have hAu : (2 : ℝ) ^ n * u = 2 * (A * u) := by rw [hA']; ring
  have hAu0 : 0 < (A : ℝ) * u := by linarith
  obtain ⟨ms, hv, hc, hfix, himg⟩ := hP n A A nr u x (2 ^ n * u) hn hu le_rfl (by omega) hx0 hx1
    le_rfl (le_of_eq hnr)
  refine ⟨ms, hv, hc, hfix, fun Y => ?_⟩
  have hI := Edge_ae_of_agree (himg Y)
  have hlines : ∀ᵐ w : TwoTorus, w.1 ∉ ({((x : ℝ) : UnitAddCircle), ((x + A * u : ℝ) : UnitAddCircle),
      ((x + 2 ^ n * u : ℝ) : UnitAddCircle)} : Set UnitAddCircle) ∧
      w.2 ∉ (fun k : ℕ => ((k * (2 ^ n * u) : ℝ) : UnitAddCircle)) '' Iic nr := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_lines
      (F := ({((x : ℝ) : UnitAddCircle), ((x + A * u : ℝ) : UnitAddCircle),
        ((x + 2 ^ n * u : ℝ) : UnitAddCircle)} : Set UnitAddCircle))
      (G := (fun k : ℕ => ((k * (2 ^ n * u) : ℝ) : UnitAddCircle)) '' Iic nr)
      (((finite_singleton _).insert _).insert _) ((finite_Iic _).image _))
    simp only [mem_setOf_eq, not_and_or, not_not] at hw
    exact hw
  have hband : ∀ w : TwoTorus, w.2 ∉ (fun k : ℕ => ((k * (2 ^ n * u) : ℝ) : UnitAddCircle)) '' Iic nr →
      x < rep w.1 → rep w.1 < x + 2 ^ n * u → w ∈ Edge_band x (2 ^ n * u) (2 ^ n * u) nr := by
    intro w hw2 h1 h2
    obtain ⟨c, hc, hc1, hc2⟩ := Edge_exists_cell (2 ^ n * u) (rep w.2) hS0 nr (rep_mem _).1
      (by rw [hnr]; exact (rep_mem _).2.le) fun k hk he => hw2 ⟨k, hk, by
        show (((k : ℝ) * (2 ^ n * u) : ℝ) : UnitAddCircle) = w.2
        rw [← he, coe_rep]⟩
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
    exact pt_mem_rect h1 h2 hc1 hc2
  have e2 : x + A * u + A * u = x + 2 ^ n * u := by rw [hAu]; ring
  have hm : ∀ᵐ w : TwoTorus,
      (w ∈ column x (x + A * u) → (w ∈ compose ms '' Y ↔ w + pt (A * u) 0 ∈ Y)) ∧
      (w ∈ column (x + A * u) (x + A * u + A * u) →
        (w ∈ compose ms '' Y ↔ w + pt (-(A * u)) 0 ∈ Y)) ∧
      (w ∈ (column x (x + 2 ^ n * u))ᶜ → (w ∈ compose ms '' Y ↔ w ∈ Y)) := by
    filter_upwards [hI, hlines] with w h1 h2
    have e := h1 (mem_univ _)
    have f0 : w.1 ≠ ((x : ℝ) : UnitAddCircle) := fun h => h2.1 (by rw [h]; exact mem_insert _ _)
    have fA : w.1 ≠ ((x + A * u : ℝ) : UnitAddCircle) := fun h =>
      h2.1 (by rw [h]; exact mem_insert_of_mem _ (mem_insert _ _))
    have f2 : w.1 ≠ ((x + 2 ^ n * u : ℝ) : UnitAddCircle) := fun h =>
      h2.1 (by rw [h]; exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
    · have r := Edge_col_rep hx0 (by linarith) hc f0 fA
      have hR : w ∈ column x (x + A * u) ∩ Edge_band x (2 ^ n * u) (2 ^ n * u) nr :=
        ⟨hc, hband w h2.2 r.1 (by linarith)⟩
      rw [e]
      show exchange _ _ _ w ∈ Y ↔ _
      rw [exchange, if_pos hR]
    · have r := Edge_col_rep (by linarith) (by linarith) hc fA (by rw [e2]; exact f2)
      have hR' : w ∈ column (x + A * u) (x + A * u + A * u) ∩
          Edge_band x (2 ^ n * u) (2 ^ n * u) nr := ⟨hc, hband w h2.2 (by linarith) (by linarith)⟩
      have hnR : w ∉ column x (x + A * u) ∩ Edge_band x (2 ^ n * u) (2 ^ n * u) nr := fun h => by
        have := Edge_c1_colrep h.1 (coe_rep w.1) (by linarith [(rep_mem w.1).1])
          (by linarith [(rep_mem w.1).2])
        linarith [this.2]
      rw [e]
      show exchange _ _ _ w ∈ Y ↔ _
      rw [exchange, if_neg hnR, if_pos hR', sub_eq_add_neg, Edge_pt_neg, neg_zero]
    · have hnR : w ∉ column x (x + A * u) ∩ Edge_band x (2 ^ n * u) (2 ^ n * u) nr := fun h =>
        hc (Edge_column_mono le_rfl (by linarith) h.1)
      have hnR' : w ∉ column (x + A * u) (x + A * u + A * u) ∩
          Edge_band x (2 ^ n * u) (2 ^ n * u) nr := fun h =>
        hc (Edge_column_mono (by linarith) (by linarith) h.1)
      rw [e]
      show exchange _ _ _ w ∈ Y ↔ _
      rw [exchange, if_neg hnR, if_neg hnR']
  exact ⟨Edge_agree_of_ae (hm.mono fun w h => h.1), Edge_agree_of_ae (hm.mono fun w h => h.2.1),
    Edge_agree_of_ae (hm.mono fun w h => h.2.2)⟩

end TwoThirds
