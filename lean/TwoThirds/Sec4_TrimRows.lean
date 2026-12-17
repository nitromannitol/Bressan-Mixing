import TwoThirds.Edge4

/-!
# Exchanging the rows of a cell before finishing its halves

The grid exchange underlying `exchange_rows` is applied with Lemma 2.2(a). In a
cell of width `ρ` the moved tiles can occupy a substantial part of the square, so
the bound proportional to the square of the grid exponent is used here.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- Exchange rows of opposite colors within each square of side `2^n u`. The
two ordinary columns become `A_{2u}` and its complement, and the rest is preserved. -/
theorem Sec4_exchange_trim_rows (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (n A M nr : ℕ)
    (u x0 : ℝ) (X Y : Set TwoTorus) (col : ℕ → Prop), 1 ≤ n → 0 < u → A ≤ M → M + A ≤ 2 ^ n →
    0 ≤ x0 → x0 + 2 ^ n * u ≤ 1 → 2 ^ n * u * nr = 1 →
    (∀ (k : ℕ) (z : TwoTorus), k * u < rep z.2 → rep z.2 < k * u + u → (z ∈ X ↔ col k)) →
    AgreeOn Y X (column x0 (x0 + A * u)) →
    AgreeOn Y Xᶜ (column (x0 + M * u) (x0 + M * u + A * u)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) ∧
      (∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u)) (column x0 (x0 + A * u)) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u))ᶜ (column (x0 + M * u) (x0 + M * u + A * u)) ∧
      AgreeOn (compose ms '' Y) Y
        (column x0 (x0 + A * u) ∪ column (x0 + M * u) (x0 + M * u + A * u))ᶜ := by
  obtain ⟨C, hC, hP⟩ := h22a
  refine ⟨C, hC, fun n A M nr u x0 X Y col hn hu hAM hMA hx0 hx1 hnr hX hY1 hY2 => ?_⟩
  have hS0 : 0 < (2 : ℝ) ^ n * u := mul_pos (by positivity) hu
  have hSu : (2 : ℝ) ^ n * u / 2 ^ n = u := by field_simp
  have hnr1 : (1 : ℝ) ≤ nr := by
    rcases Nat.eq_zero_or_pos nr with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hnr; exact absurd hnr zero_ne_one
    · exact_mod_cast h
  have hS1 : 2 ^ n * u ≤ (1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hnr1 hS0.le; linarith
  have hMAu : ((M : ℝ) + A) * u ≤ 2 ^ n * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMA) hu.le
  have hMu : 0 ≤ (M : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)), σ = fun j =>
      Edge_rowSwap n A M hAM hMA fun b => ¬ (col (2 ^ n * j + b) ↔ (2 ^ n * j + b) % 2 = 0) := ⟨_, rfl⟩
  have hinv : ∀ j, (σ j)⁻¹ = σ j := fun j => by rw [hσ]; rfl
  choose ms hms using fun j : ℕ => hP n x0 (2 ^ n * u * j) (2 ^ n * u) (σ j) hn hS0 hS1
  have hbox : ∀ j ∈ List.range nr, Edge_SqBox x0 (2 ^ n * u * j) (2 ^ n * u) := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ nr := by exact_mod_cast List.mem_range.1 hj
    have k1 := mul_le_mul_of_nonneg_left h1 hS0.le
    exact ⟨hS0, hx0, hx1, mul_nonneg hS0.le (Nat.cast_nonneg _), by linarith⟩
  have hpw : (List.range nr).Pairwise fun (i j : ℕ) =>
      Disjoint (rect x0 (2 ^ n * u * i) (2 ^ n * u) (2 ^ n * u))
        (rect x0 (2 ^ n * u * j) (2 ^ n * u) (2 ^ n * u)) :=
    List.nodup_range.imp_of_mem fun hi hj hne => Set.disjoint_left.2 fun z h h' => hne (by
      have b := hbox _ hi
      have b' := hbox _ hj
      obtain ⟨-, a1, a2⟩ := (Edge_mem_rect_box b.x0 b.x1 b.y0 b.y1 z).1 h
      obtain ⟨-, c1, c2⟩ := (Edge_mem_rect_box b'.x0 b'.x1 b'.y0 b'.y1 z).1 h'
      exact Edge_nat_eq_of_box (u := rep z.2) hS0 (by linarith) (by linarith) (by linarith)
        (by linarith))
  have hPI := Edge_permute_image (List.range nr) (fun _ => x0) (fun j => 2 ^ n * u * j) (2 ^ n * u) n
    σ ms hbox hpw (fun j _ μ hμ => ((hms j).1 μ hμ).1) (fun j _ => (hms j).2.2.2) Y
  have hval : ∀ μ ∈ (List.range nr).flatMap ms, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hμ; exact (hms j).1 μ hj
  have hfix : ∀ z, z ∉ column x0 (x0 + 2 ^ n * u) → compose ((List.range nr).flatMap ms) z = z :=
    fun z hz => Edge_compose_flatMap_fix ms z _ fun j _ => (hms j).2.2.1 z fun hc => hz (by
      obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
      exact ⟨a, ha, rfl⟩)
  have hcost : totalCost ((List.range nr).flatMap ms) ≤
      nr * (C * n ^ 2 * (2 ^ n * u) ^ 2) := by
    rw [totalCost_flatMap]
    refine (List.sum_le_card_nsmul _ (C * n ^ 2 * (2 ^ n * u) ^ 2)
      (fun c hc => ?_)).trans (le_of_eq ?_)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
      exact (hms j).2.1
    · rw [List.length_map, List.length_range, nsmul_eq_mul]
  have hlines : ∀ᵐ w : TwoTorus,
      w.1 ∉ (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n) ∧
      w.2 ∉ (fun k : ℕ => ((k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n * nr) := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_lines
      (F := (fun k : ℕ => ((x0 + k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n))
      (G := (fun k : ℕ => ((k * u : ℝ) : UnitAddCircle)) '' Iic (2 ^ n * nr))
      ((finite_Iic _).image _) ((finite_Iic _).image _))
    simp only [mem_setOf_eq, not_and_or, not_not] at hw
    exact hw
  have hE2 : ∀ᵐ w : TwoTorus, ∀ p : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
      (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ column x0 (x0 + A * u) →
        (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Y ↔ w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ X)) ∧
      (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ column (x0 + M * u) (x0 + M * u + A * u) →
        (w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Y ↔ w + Edge_tileOff (2 ^ n * u) n p.1 p.2 ∈ Xᶜ)) :=
    ae_all_iff.2 fun p => (Edge_ae_add (Edge_tileOff (2 ^ n * u) n p.1 p.2)
      ((Edge_ae_of_agree hY1).and (Edge_ae_of_agree hY2))).mono fun w hw => hw
  have hmaster : ∀ᵐ w : TwoTorus,
      (w ∈ column x0 (x0 + A * u) →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ stripes (2 * u))) ∧
      (w ∈ column (x0 + M * u) (x0 + M * u + A * u) →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ (stripes (2 * u))ᶜ)) ∧
      (w ∈ (column x0 (x0 + A * u) ∪ column (x0 + M * u) (x0 + M * u + A * u))ᶜ →
        (w ∈ compose ((List.range nr).flatMap ms) '' Y ↔ w ∈ Y)) := by
    filter_upwards [hPI, hE2, hlines] with w h1 h2 h3
    have hF : ∀ k : ℕ, k ≤ 2 ^ n → w.1 ≠ ((x0 + k * u : ℝ) : UnitAddCircle) :=
      fun k hk h => h3.1 ⟨k, hk, h.symm⟩
    have f0 : w.1 ≠ (x0 : UnitAddCircle) := by simpa using hF 0 (Nat.zero_le _)
    have fA := hF A (by omega)
    have fM := hF M (by omega)
    have fMA : w.1 ≠ ((x0 + M * u + A * u : ℝ) : UnitAddCircle) := by
      have := hF (M + A) hMA; rwa [Nat.cast_add, add_mul, ← add_assoc] at this
    by_cases hin : x0 < rep w.1 ∧ rep w.1 < x0 + 2 ^ n * u
    swap
    · have hout : ∀ j ∈ List.range nr, w ∉ rect x0 (2 ^ n * u * j) (2 ^ n * u) (2 ^ n * u) :=
        fun j hj hw => hin ((Edge_mem_rect_box (hbox j hj).x0 (hbox j hj).x1 (hbox j hj).y0
          (hbox j hj).y1 w).1 hw).1
      refine ⟨fun hc => absurd ?_ hin, fun hc => absurd ?_ hin, fun _ => h1.1 hout⟩
      · have := Edge_col_rep hx0 (by linarith) hc f0 fA; constructor <;> linarith
      · have := Edge_col_rep (by linarith) (by linarith) hc fM fMA; constructor <;> linarith
    obtain ⟨a, ha, ha1, ha2⟩ := Edge_exists_cell u (rep w.1 - x0) hu (2 ^ n) (by linarith)
      (by push_cast; linarith) fun k hk he => hF k hk (by
        rw [show x0 + (k : ℝ) * u = rep w.1 by linarith, coe_rep])
    obtain ⟨c, hc, hc1, hc2⟩ := Edge_exists_cell u (rep w.2) hu (2 ^ n * nr) (rep_mem _).1
      (by push_cast; linarith [(rep_mem w.2).2]) fun k hk he => h3.2 ⟨k, hk, by
        show (((k : ℝ) * u : ℝ) : UnitAddCircle) = w.2; rw [← he, coe_rep]⟩
    have h2n : 0 < 2 ^ n := by positivity
    obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ n) × Fin (2 ^ n), (κ.1 : ℕ) = a ∧
        (κ.2 : ℕ) = c % 2 ^ n := ⟨(⟨a, ha⟩, ⟨c % 2 ^ n, Nat.mod_lt _ h2n⟩), rfl, rfl⟩
    have hj : c / 2 ^ n < nr := (Nat.div_lt_iff_lt_mul h2n).2 (by rw [mul_comm]; exact hc)
    have hcj : 2 ^ n * (c / 2 ^ n) + (κ.2 : ℕ) = c := by rw [hκ2]; exact Nat.div_add_mod c (2 ^ n)
    set j := c / 2 ^ n with hjdef
    have e2 : (c : ℝ) = 2 ^ n * j + ((κ.2 : ℕ) : ℝ) := by rw [← hcj]; push_cast; ring
    rw [e2] at hc1 hc2
    rw [← hκ1] at ha1 ha2
    have hjL : j ∈ List.range nr := List.mem_range.2 hj
    have hwt : w ∈ tile x0 (2 ^ n * u * j) (2 ^ n * u) n κ := by
      rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
      unfold tile; rw [hSu]
      exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
    have himg := h1.2 j hjL κ hwt
    rw [hinv] at himg
    have hz := Edge_tile_translate (κ := σ j κ) hwt
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := Edge_tile_rep (hbox j hjL) hz
    have hv2 : (σ j κ).2 = κ.2 := by rw [hσ]; rfl
    rw [hSu, hv2] at z3 z4
    rw [hSu] at z1 z2
    have hXz := hX (2 ^ n * j + κ.2) _ (by push_cast; linarith) (by push_cast; linarith)
    have hst : w ∈ stripes (2 * u) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0 := by
      have := Edge_stripes_band hu (2 ^ n * j + κ.2) 1 one_pos w (by push_cast; linarith)
        (by push_cast; linarith)
      rwa [Nat.cast_one, mul_one, Nat.div_one] at this
    have hY := h2 (κ, σ j κ)
    refine ⟨fun hcol => ?_, fun hcol => ?_, fun hcol => ?_⟩
    · have cw := Edge_col_rep hx0 (by linarith) hcol f0 fA
      have ia := Edge_idx_of_col (t := rep w.1) (a := κ.1) (lo := 0) (hi := A) hu (by linarith)
        (by linarith) (by simp only [Nat.cast_zero, zero_mul, add_zero]; exact cw.1) cw.2
      rw [himg, hst]
      by_cases hb : col (2 ^ n * j + (κ.2 : ℕ)) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0
      · have hv : ((σ j κ).1 : ℕ) = κ.1 := by
          rw [hσ]; exact Edge_rowSwap_fst_of_not fun h => h hb
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := 0) (hi := A) hu (Nat.zero_le _) ia.2 z1 z2
        rw [(hY.1 ⟨_, ⟨by simpa using cz.1, cz.2⟩, coe_rep _⟩), hXz]; exact hb
      · have hv : ((σ j κ).1 : ℕ) = κ.1 + M := by
          rw [hσ]; exact Edge_rowSwap_fst_lt hb ia.2
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := M) (hi := M + A) hu (by omega) (by omega) z1 z2
        rw [(hY.2 ⟨_, ⟨cz.1, by push_cast at cz; linarith [cz.2]⟩, coe_rep _⟩), mem_compl_iff,
          hXz]
        exact not_iff.1 hb
    · have cw := Edge_col_rep (by linarith) (by linarith) hcol fM fMA
      have ia := Edge_idx_of_col (t := rep w.1) (a := κ.1) (lo := M) (hi := M + A) hu (by linarith)
        (by linarith) cw.1 (by push_cast; linarith [cw.2])
      rw [himg, mem_compl_iff, hst]
      by_cases hb : col (2 ^ n * j + (κ.2 : ℕ)) ↔ (2 ^ n * j + (κ.2 : ℕ)) % 2 = 0
      · have hv : ((σ j κ).1 : ℕ) = κ.1 := by
          rw [hσ]; exact Edge_rowSwap_fst_of_not fun h => h hb
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := M) (hi := M + A) hu ia.1 ia.2 z1 z2
        rw [(hY.2 ⟨_, ⟨cz.1, by push_cast at cz; linarith [cz.2]⟩, coe_rep _⟩), mem_compl_iff,
          hXz]
        exact not_congr hb
      · have hv : ((σ j κ).1 : ℕ) = κ.1 - M := by
          rw [hσ]; exact Edge_rowSwap_fst_ge (hAM := hAM) hb ia.1 ia.2
        rw [hv] at z1 z2
        have cz := Edge_col_of_idx (lo := 0) (hi := A) hu (Nat.zero_le _) (by omega) z1 z2
        rw [(hY.1 ⟨_, ⟨by simpa using cz.1, cz.2⟩, coe_rep _⟩), hXz]
        exact (not_iff.1 fun h => hb h.symm).symm
    · have hn1 : ¬ ((κ.1 : ℕ) < A) := fun h => hcol (Or.inl ⟨_, by
        have := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := 0) (hi := A) hu (Nat.zero_le _) h
          (by linarith) (by linarith)
        exact ⟨by simpa using this.1, this.2⟩, coe_rep _⟩)
      have hn2 : ¬ (M ≤ (κ.1 : ℕ) ∧ (κ.1 : ℕ) < M + A) := fun h => hcol (Or.inr ⟨_, by
        have := Edge_col_of_idx (x0 := x0) (t := rep w.1) (lo := M) (hi := M + A) hu h.1 h.2
          (by linarith) (by linarith)
        push_cast at this
        exact ⟨this.1, by linarith [this.2]⟩, coe_rep _⟩)
      have hκ : σ j κ = κ := by
        rw [hσ]; by_contra hne; exact (Edge_rowSwap_moved hne).2.elim hn1 hn2
      rw [himg, hκ, Edge_tileOff_self, add_zero]
  exact ⟨_, hval, hcost, hfix, Edge_agree_of_ae (hmaster.mono fun w h => h.1),
    Edge_agree_of_ae (hmaster.mono fun w h => h.2.1), Edge_agree_of_ae (hmaster.mono fun w h => h.2.2)⟩

end TwoThirds
