import TwoThirds.Edge13

/-! # Lemma 3.1, Step 2: exchanges of columns of squares by Lemma 2.2(a) (tex 288: "We move the
squares prepared for `a` next to the left arm, at the same heights, by Lemma 2.2(a)"; "which we
exchange with its place in the core at cost `O(wΛ²)` by Lemma 2.2(a)"). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The squares `[x₀, x₀ + S] × [jD, jD + S]`, `j < n_r`. -/
def Edge_band (x0 S D : ℝ) (nr : ℕ) : Set TwoTorus := ⋃ (j : ℕ) (_ : j < nr), rect x0 (j * D) S S

/-- Lemma 2.2(a) in the squares `[x₀, x₀ + 2^n u] × [jD, jD + 2^n u]`, `j < n_r`, with the
permutation that exchanges the tiles of the columns `a < A` with those of the columns `a + M`: in
these squares, the columns `[x₀, x₀ + Au]` and `[x₀ + Mu, x₀ + Mu + Au]` are exchanged by
translations, at cost `n_r C n² (2^n u)²`; the rest of the torus is fixed. The image of every set
is its preimage under the exchange. -/
theorem Edge_swap_image (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (n A M nr : ℕ)
    (u x0 D : ℝ), 1 ≤ n → 0 < u → A ≤ M → M + A ≤ 2 ^ n → 0 ≤ x0 → x0 + 2 ^ n * u ≤ 1 →
    2 ^ n * u ≤ D → nr * D ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) ∧
      (∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus, AgreeOn (compose ms '' Y)
        {w | exchange (column x0 (x0 + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
          (column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
          (pt (M * u) 0) w ∈ Y} univ := by
  obtain ⟨C, hC, hP⟩ := h22a
  refine ⟨C, hC, fun n A M nr u x0 D hn hu hAM hMA hx0 hx1 hSD hnr => ?_⟩
  have hS0 : 0 < (2 : ℝ) ^ n * u := mul_pos (by positivity) hu
  have hD0 : 0 < D := by linarith
  have hSu : (2 : ℝ) ^ n * u / 2 ^ n = u := by field_simp
  have hS1 : 2 ^ n * u ≤ (1 : ℝ) := by linarith
  have hMAu : ((M : ℝ) + A) * u ≤ 2 ^ n * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMA) hu.le
  have hAMu : (A : ℝ) * u ≤ M * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hAM) hu.le
  have hA0 : 0 ≤ (A : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu.le
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)),
      σ = Edge_rowSwap n A M hAM hMA fun _ => True := ⟨_, rfl⟩
  have hinv : σ⁻¹ = σ := by rw [hσ]; rfl
  choose ms hms using fun j : ℕ => hP n x0 ((j : ℝ) * D) (2 ^ n * u) σ hn hS0 hS1
  have hjD : ∀ j : ℕ, j < nr → (j : ℝ) * D + 2 ^ n * u ≤ 1 := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ nr := by exact_mod_cast hj
    have k1 := mul_le_mul_of_nonneg_right h1 hD0.le
    linarith
  have hbox : ∀ j ∈ List.range nr, Edge_SqBox x0 ((j : ℝ) * D) (2 ^ n * u) := fun j hj =>
    ⟨hS0, hx0, hx1, mul_nonneg (Nat.cast_nonneg _) hD0.le, hjD j (List.mem_range.1 hj)⟩
  have hpw : (List.range nr).Pairwise fun (i j : ℕ) =>
      Disjoint (rect x0 ((i : ℝ) * D) (2 ^ n * u) (2 ^ n * u))
        (rect x0 ((j : ℝ) * D) (2 ^ n * u) (2 ^ n * u)) :=
    List.nodup_range.imp_of_mem fun hi hj hne => Set.disjoint_left.2 fun z h h' => hne
      (Edge_row_eq hD0 hSD hx0 hx1 hx0 hx1 (hjD _ (List.mem_range.1 hi))
        (hjD _ (List.mem_range.1 hj)) h h')
  have hval : ∀ μ ∈ (List.range nr).flatMap ms, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hμ; exact (hms j).1 μ hj
  have hfix : ∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ((List.range nr).flatMap ms) z = z :=
    fun z hz => Edge_compose_flatMap_fix ms z _ fun j _ => (hms j).2.2.1 z fun hc => hz (by
      obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
      exact ⟨a, ha, rfl⟩)
  have hcost : totalCost ((List.range nr).flatMap ms) ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) := by
    rw [totalCost_flatMap]
    refine (List.sum_le_card_nsmul _ (C * n ^ 2 * (2 ^ n * u) ^ 2) fun c hc => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc; exact (hms j).2.1
    · rw [List.length_map, List.length_range, nsmul_eq_mul]
  refine ⟨_, hval, hcost, hfix, fun Y => ?_⟩
  have hPI := Edge_permute_image (List.range nr) (fun _ => x0) (fun j => (j : ℝ) * D)
    (2 ^ n * u) n (fun _ => σ) ms hbox hpw (fun j _ μ hμ => ((hms j).1 μ hμ).1)
    (fun j _ => (hms j).2.2.2) Y
  have hlines : ∀ᵐ w : TwoTorus,
      w.1 ∉ (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n) ∧
      w.2 ∉ (fun p : ℕ × ℕ => (((p.1 : ℝ) * D + p.2 * u : ℝ) : UnitAddCircle)) ''
        (Iio nr ×ˢ Iic (2 ^ n)) := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_lines
      (F := (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n))
      (G := (fun p : ℕ × ℕ => (((p.1 : ℝ) * D + p.2 * u : ℝ) : UnitAddCircle)) ''
        (Iio nr ×ˢ Iic (2 ^ n)))
      ((finite_Iic _).image _) (((finite_Iio _).prod (finite_Iic _)).image _))
    simp only [mem_setOf_eq, not_and_or, not_not] at hw
    exact hw
  refine Edge_agree_of_ae ?_
  filter_upwards [hPI, hlines] with w h1 h3
  intro _
  by_cases hB : ∃ j < nr, w ∈ rect x0 ((j : ℝ) * D) (2 ^ n * u) (2 ^ n * u)
  swap
  · have hout : ∀ j ∈ List.range nr, w ∉ rect x0 ((j : ℝ) * D) (2 ^ n * u) (2 ^ n * u) :=
      fun j hj hw => hB ⟨j, List.mem_range.1 hj, hw⟩
    have nB : w ∉ Edge_band x0 (2 ^ n * u) D nr := fun h => by
      obtain ⟨j, hj, hw⟩ := mem_iUnion₂.1 h; exact hB ⟨j, hj, hw⟩
    rw [h1.1 hout, Edge_ex_out
      (R := column x0 (x0 + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
      (R' := column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
      (fun h => nB h.2) (fun h => nB h.2)]
  obtain ⟨j, hj, hwj⟩ := hB
  have hjL : j ∈ List.range nr := List.mem_range.2 hj
  have hBw : w ∈ Edge_band x0 (2 ^ n * u) D nr := mem_iUnion₂.2 ⟨j, hj, hwj⟩
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := (Edge_mem_rect_box (hbox j hjL).x0 (hbox j hjL).x1
    (hbox j hjL).y0 (hbox j hjL).y1 w).1 hwj
  have hF : ∀ k : ℕ, k ≤ 2 ^ n → w.1 ≠ ((x0 + k * u : ℝ) : UnitAddCircle) :=
    fun k hk h => h3.1 ⟨k, hk, h.symm⟩
  obtain ⟨a, ha, ha1, ha2⟩ := Edge_exists_cell u (rep w.1 - x0) hu (2 ^ n) (by linarith)
    (by push_cast; linarith) fun k hk he => hF k hk (by
      rw [show x0 + (k : ℝ) * u = rep w.1 by linarith, coe_rep])
  obtain ⟨c, hc, hc1, hc2⟩ := Edge_exists_cell u (rep w.2 - j * D) hu (2 ^ n) (by linarith)
    (by push_cast; linarith) fun k hk he => h3.2 ⟨(j, k), ⟨hj, hk⟩, by
      show (((j : ℝ) * D + k * u : ℝ) : UnitAddCircle) = w.2
      rw [show (j : ℝ) * D + k * u = rep w.2 by linarith, coe_rep]⟩
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ n) × Fin (2 ^ n), (κ.1 : ℕ) = a ∧ (κ.2 : ℕ) = c :=
    ⟨(⟨a, ha⟩, ⟨c, hc⟩), rfl, rfl⟩
  have hwt : w ∈ tile x0 ((j : ℝ) * D) (2 ^ n * u) n κ := by
    rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
    unfold tile; rw [hSu]
    exact pt_mem_rect (by rw [hκ1]; linarith) (by rw [hκ1]; linarith) (by rw [hκ2]; linarith)
      (by rw [hκ2]; linarith)
  have himg := h1.2 j hjL κ hwt
  simp only [hinv] at himg
  rw [himg]
  have hv2 : (σ κ).2 = κ.2 := by rw [hσ]; rfl
  have hto : ∀ i : ℤ, ((σ κ).1 : ℤ) = (κ.1 : ℤ) + i →
      Edge_tileOff (2 ^ n * u) n κ (σ κ) = pt (i * u) 0 := fun i hi => by
    have hi' : (((σ κ).1 : ℕ) : ℝ) = ((κ.1 : ℕ) : ℝ) + i := by exact_mod_cast hi
    rw [Edge_tileOff, hv2, hi', hSu]
    congr 1 <;> ring
  by_cases hb1 : a < A
  · -- the first column goes to the second
    have hv : ((σ κ).1 : ℕ) = κ.1 + M := by
      rw [hσ]; exact Edge_rowSwap_fst_lt trivial (by rw [hκ1]; exact hb1)
    have cz := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := 0) (hi := A) hu (Nat.zero_le _)
      hb1 (by linarith) (by linarith)
    have hR : w ∈ column x0 (x0 + A * u) := ⟨_, ⟨by simpa using cz.1, cz.2⟩, coe_rep _⟩
    rw [hto M (by rw [hv]; push_cast; ring), Edge_ex_pos
      (R := column x0 (x0 + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
      (R' := column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr) ⟨hR, hBw⟩]
    push_cast; rfl
  by_cases hb2 : M ≤ a ∧ a < M + A
  · -- the second column goes to the first
    have hv : ((σ κ).1 : ℕ) = κ.1 - M := by
      rw [hσ]; exact Edge_rowSwap_fst_ge (hAM := hAM) trivial (by rw [hκ1]; exact hb2.1)
        (by rw [hκ1]; exact hb2.2)
    have cz := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := M) (hi := M + A) hu hb2.1 hb2.2
      (by linarith) (by linarith)
    have hR' : w ∈ column (x0 + M * u) (x0 + M * u + A * u) :=
      ⟨_, ⟨cz.1, by push_cast at cz; linarith [cz.2]⟩, coe_rep _⟩
    have hMa : (M : ℝ) * u ≤ a * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hb2.1) hu.le
    have hR : w ∉ column x0 (x0 + A * u) :=
      Edge_not_mem_column hx0 (by linarith) (Or.inr (by linarith))
    rw [hto (-(M : ℤ)) (by rw [hv, hκ1]; push_cast [hb2.1]; ring),
      Edge_ex_mid (R := column x0 (x0 + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
        (R' := column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
        (fun h => hR h.1) ⟨hR', hBw⟩, sub_eq_add_neg, Edge_pt_neg, neg_zero]
    push_cast; ring_nf
  · -- the other columns stay
    have hκ : σ κ = κ := by
      rw [hσ]; by_contra hne
      exact (Edge_rowSwap_moved hne).2.elim (by rw [hκ1]; exact hb1)
        (by rw [hκ1]; exact hb2)
    have hAa : (A : ℝ) * u ≤ a * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hb1) hu.le
    have hR : w ∉ column x0 (x0 + A * u) :=
      Edge_not_mem_column hx0 (by linarith) (Or.inr (by linarith))
    have hR' : w ∉ column (x0 + M * u) (x0 + M * u + A * u) := by
      rcases Nat.lt_or_ge a M with h | h
      · have : ((a + 1 : ℕ) : ℝ) * u ≤ M * u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
        push_cast at this
        exact Edge_not_mem_column (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
      · have h' : M + A ≤ a := by omega
        have : ((M + A : ℕ) : ℝ) * u ≤ a * u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h') hu.le
        push_cast at this
        exact Edge_not_mem_column (by linarith) (by linarith) (Or.inr (by linarith))
    rw [hκ, Edge_tileOff_self, add_zero, Edge_ex_out
      (R := column x0 (x0 + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
      (R' := column (x0 + M * u) (x0 + M * u + A * u) ∩ Edge_band x0 (2 ^ n * u) D nr)
      (fun h => hR h.1) (fun h => hR' h.1)]

end TwoThirds
