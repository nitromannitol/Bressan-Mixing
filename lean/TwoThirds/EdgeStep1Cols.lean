import TwoThirds.EdgeStep1Swap

/-! # Lemma 3.1, Step 1: the columns of width `4δ`, with the repair of tex 274.

This file repairs tex 274 of the paper. There the rows of height `e/2` of the two columns of width
`4δ` at the right edges of the cores at `c` and `c' = c + ρ` are exchanged by Lemma 2.2(b) in squares
of side `2ρ` that contain both columns. Such squares stick out of `N ∪ gap ∪ N'`, which has width
`3ρ/2`. Lemma 2.2(b) fixes points pointwise only outside its square, while Lemma 3.1 claims that every
point left of `N` is fixed and every point right of `N'` moves down by `3H`.

The repair uses squares of side `ρ` and one more exchange, with the same resulting set and the same
cost bound `O(wΛ³)`. Let `x0` be the left edge of the first column and `T = [x0 + ρ − 4δ, x0 + ρ]`, the
column of width `4δ` just left of the second column; `T` lies in the core at `c'`, so it carries the
same rows as the second column.
1. The exchange of rows of tex 274 is made between the first column and `T`, by Lemma 2.2(b) in the
   squares of side `ρ` on `[x0, x0 + ρ]`, stacked vertically (`exchange_rows`).
2. `T` is exchanged whole with the second column, in the squares of side `8δ` on the two columns
   (`Edge_swap_cols`).
3. The second column is shifted by `e/2`, as printed.

Afterwards both columns are prepared, `T` agrees again with its old pattern, the set is unchanged
elsewhere, and every point outside `[x0, x0 + ρ + 4δ]` is fixed. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The image after the three parts of the repair, a.e.: `stripes e` on the two columns, `Y`
elsewhere. Here `b = 4δ`, `Y1` is the set after the exchange of rows, `Y2` after the swap of `T`. -/
theorem Edge_c1_ae {x0 b ρ e H : ℝ} {X0 Y Y1 Y2 : Set TwoTorus}
    (hX0 : X0 = stripes H ∨ X0 = (stripes H)ᶜ)
    (hup : ∀ w, up (e / 2) w ∈ stripes e ↔ w ∉ stripes e)
    (hx0 : 0 ≤ x0) (hb : 0 < b) (h2b : 2 * b ≤ ρ) (hx1 : x0 + ρ + b ≤ 1)
    (hY2 : AgreeOn Y X0ᶜ (column (x0 + ρ - b) (x0 + ρ + b)))
    (o1 : AgreeOn Y1 (stripes e) (column x0 (x0 + b)))
    (o2 : AgreeOn Y1 (stripes e)ᶜ (column (x0 + (ρ - b)) (x0 + (ρ - b) + b)))
    (o3 : AgreeOn Y1 Y (column x0 (x0 + b) ∪ column (x0 + (ρ - b)) (x0 + (ρ - b) + b))ᶜ)
    (s1 : AgreeOn Y2 {w | w + pt b 0 ∈ Y1} (column (x0 + ρ - b) (x0 + ρ - b + b)))
    (s2 : AgreeOn Y2 {w | w + pt (-b) 0 ∈ Y1} (column (x0 + ρ - b + b) (x0 + ρ - b + b + b)))
    (s3 : AgreeOn Y2 Y1 (column (x0 + ρ - b) (x0 + ρ - b + 2 * b))ᶜ) :
    AgreeOn ((Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2) (stripes e)
        (column x0 (x0 + b)) ∧
      AgreeOn ((Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2) (stripes e)
        (column (x0 + ρ) (x0 + ρ + b)) ∧
      AgreeOn ((Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2) Y
        (column x0 (x0 + b) ∪ column (x0 + ρ) (x0 + ρ + b))ᶜ := by
  have hlines : ∀ᵐ w : TwoTorus,
      w.1 ∉ ((↑) : ℝ → UnitAddCircle) '' ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) ∧
      w.2 ∉ (∅ : Set UnitAddCircle) := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_lines
      (F := ((↑) : ℝ → UnitAddCircle) '' ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ))
      (G := ∅) ((Set.toFinite _).image _) finite_empty)
    simp only [mem_setOf_eq, not_and_or, not_not] at hw
    exact hw
  have hm : ∀ᵐ w : TwoTorus,
      (w ∈ column x0 (x0 + b) →
        (w ∈ (Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2 ↔ w ∈ stripes e)) ∧
      (w ∈ column (x0 + ρ) (x0 + ρ + b) →
        (w ∈ (Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2 ↔ w ∈ stripes e)) ∧
      (w ∈ (column x0 (x0 + b) ∪ column (x0 + ρ) (x0 + ρ + b))ᶜ →
        (w ∈ (Move.shift (x0 + ρ) (x0 + ρ + b) (e / 2)).map '' Y2 ↔ w ∈ Y)) := by
    filter_upwards [Edge_ae_of_agree hY2, Edge_ae_add (pt b 0) (Edge_ae_of_agree hY2),
      Edge_ae_of_agree o1, Edge_ae_up (e / 2) (Edge_ae_add (pt (-b) 0) (Edge_ae_of_agree o2)),
      Edge_ae_of_agree o3, Edge_ae_add (pt b 0) (Edge_ae_of_agree o3), Edge_ae_of_agree s1,
      Edge_ae_up (e / 2) (Edge_ae_of_agree s2), Edge_ae_of_agree s3, hlines]
      with w a1 a1t o1w o2t o3w o3t s1w s2u s3w hl
    have fl : ∀ a : ℝ, a ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) →
        w.1 ≠ ((a : ℝ) : UnitAddCircle) := fun a ha h => hl.1 ⟨a, ha, h.symm⟩
    have r0 : 0 < rep w.1 := lt_of_le_of_ne (rep_mem _).1 fun h =>
      fl 0 (by simp only [mem_insert_iff, mem_singleton_iff, true_or]) (by rw [h, coe_rep])
    have hr1 := (rep_mem w.1).2
    have rt : ∀ a : ℝ, 0 ≤ rep w.1 + a → rep w.1 + a < 1 →
        rep (w.1 + (a : UnitAddCircle)) = rep w.1 + a := fun a h0 h1 => Edge_c1_repadd _ _ h0 h1
    have m1 : x0 ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true]
    have m2 : x0 + b ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true]
    have m3 : x0 + ρ - b ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true]
    have m4 : x0 + ρ ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true]
    have m5 : x0 + ρ + b ∈ ({0, x0, x0 + b, x0 + ρ - b, x0 + ρ, x0 + ρ + b} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true]
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · have r := Edge_col_rep hx0 (by linarith) hw (fl x0 m1) (fl (x0 + b) m2)
      have n2 : w ∉ column (x0 + ρ) (x0 + ρ + b) :=
        Edge_c1_nmem (by linarith) hx1 r0 (Or.inl (by linarith [r.2]))
      have nx : w ∉ column (x0 + ρ - b) (x0 + ρ - b + 2 * b) :=
        Edge_c1_nmem (by linarith) (by linarith) r0 (Or.inl (by linarith [r.2]))
      rw [Edge_shift_image, or_iff_right (fun h => n2 h.1), and_iff_right n2, s3w nx, o1w hw]
    · have r := Edge_col_rep (by linarith) hx1 hw (fl (x0 + ρ) m4) (fl (x0 + ρ + b) m5)
      rw [Edge_shift_image, or_iff_left (fun h => h.1 hw), and_iff_right hw]
      have hu2 : up (e / 2) w ∈ column (x0 + ρ - b + b) (x0 + ρ - b + b + b) :=
        Edge_c1_mem _ (show x0 + ρ - b + b ≤ rep w.1 by linarith)
          (show rep w.1 ≤ x0 + ρ - b + b + b by linarith)
      rw [s2u hu2]
      show up (e / 2) w + pt (-b) 0 ∈ Y1 ↔ _
      have e1 : rep (up (e / 2) w + pt (-b) 0).1 = rep w.1 + -b :=
        rt (-b) (by linarith) (by linarith)
      have hv : up (e / 2) w + pt (-b) 0 ∈ column (x0 + (ρ - b)) (x0 + (ρ - b) + b) :=
        Edge_c1_mem _ (by rw [e1]; linarith) (by rw [e1]; linarith)
      rw [o2t hv, mem_compl_iff, Edge_c1_stripes, hup w, not_not]
    · have n1 : w ∉ column x0 (x0 + b) := fun h => hw (Or.inl h)
      have n2 : w ∉ column (x0 + ρ) (x0 + ρ + b) := fun h => hw (Or.inr h)
      rw [Edge_shift_image, or_iff_right (fun h => n2 h.1), and_iff_right n2]
      by_cases hT : x0 + ρ - b < rep w.1 ∧ rep w.1 < x0 + ρ
      · have hwx : w ∈ column (x0 + ρ - b) (x0 + ρ - b + b) :=
          Edge_c1_mem w (by linarith) (by linarith)
        rw [s1w hwx]
        show w + pt b 0 ∈ Y1 ↔ w ∈ Y
        have e1 : rep (w + pt b 0).1 = rep w.1 + b := rt b (by linarith) (by linarith)
        have hv1 : w + pt b 0 ∈ (column x0 (x0 + b) ∪ column (x0 + (ρ - b)) (x0 + (ρ - b) + b))ᶜ := by
          rintro (h | h)
          · exact Edge_c1_nmem hx0 (by linarith) (by rw [e1]; linarith)
              (Or.inr (by rw [e1]; linarith)) h
          · exact Edge_c1_nmem (by linarith) (by linarith) (by rw [e1]; linarith)
              (Or.inr (by rw [e1]; linarith)) h
        have hv2 : w + pt b 0 ∈ column (x0 + ρ - b) (x0 + ρ + b) :=
          Edge_c1_mem _ (by rw [e1]; linarith) (by rw [e1]; linarith)
        have hw2 : w ∈ column (x0 + ρ - b) (x0 + ρ + b) := Edge_c1_mem _ (by linarith) (by linarith)
        rw [o3t hv1, a1t hv2, a1 hw2, mem_compl_iff, mem_compl_iff, Edge_c1_X0 hX0]
      · have hout : rep w.1 < x0 + ρ - b ∨ x0 + ρ + b < rep w.1 := by
          by_contra hc
          have hc1 : x0 + ρ - b ≤ rep w.1 := not_lt.1 fun h => hc (Or.inl h)
          have hc2 : rep w.1 ≤ x0 + ρ + b := not_lt.1 fun h => hc (Or.inr h)
          rcases lt_trichotomy (rep w.1) (x0 + ρ) with h | h | h
          · have h' : rep w.1 = x0 + ρ - b := by
              by_contra h'
              exact hT ⟨lt_of_le_of_ne hc1 (Ne.symm h'), h⟩
            exact fl (x0 + ρ - b) m3 (by rw [← h', coe_rep])
          · exact fl (x0 + ρ) m4 (by rw [← h, coe_rep])
          · exact n2 (Edge_c1_mem w h.le hc2)
        have hnx : w ∉ column (x0 + ρ - b) (x0 + ρ - b + 2 * b) :=
          Edge_c1_nmem (by linarith) (by linarith) r0
            (by rcases hout with h | h; exacts [Or.inl h, Or.inr (by linarith)])
        have hn13 : w ∈ (column x0 (x0 + b) ∪ column (x0 + (ρ - b)) (x0 + (ρ - b) + b))ᶜ := by
          rintro (h | h)
          · exact n1 h
          · exact Edge_c1_nmem (by linarith) (by linarith) r0
              (by rcases hout with h' | h'; exacts [Or.inl (by linarith), Or.inr (by linarith)]) h
        rw [s3w hnx, o3w hn13]
  exact ⟨Edge_agree_of_ae (hm.mono fun w h => h.1), Edge_agree_of_ae (hm.mono fun w h => h.2.1),
    Edge_agree_of_ae (hm.mono fun w h => h.2.2)⟩

/-- The columns of width `4δ = b₁` of Step 1 (tex 274, repaired): the first `[x0, x0 + b₁]` in a
part where the set is `X0 ∈ {A_H, A_Hᶜ}`, the second `[x0 + ρ, x0 + ρ + b₁]` in a part where it is
`X0ᶜ`. -/
theorem Edge_step1_cols (h22a : lemma_2_2_a_statement) (h22b : lemma_2_2_b_statement) :
    ∃ C > (0 : ℝ), ∀ (k t : ℕ), 3 ≤ k → ∀ (x0 : ℝ) (X0 Y : Set TwoTorus),
    (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    0 ≤ x0 → x0 + Par.rho k t + edgeB k t 1 ≤ 1 →
    AgreeOn Y X0 (column x0 (x0 + edgeB k t 1)) →
    AgreeOn Y X0ᶜ (column (x0 + Par.rho k t - edgeB k t 1) (x0 + Par.rho k t + edgeB k t 1)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      totalCost ms ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (∀ z, z ∉ column x0 (x0 + Par.rho k t + edgeB k t 1) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (column x0 (x0 + edgeB k t 1)) ∧
      AgreeOn (compose ms '' Y) (stripes (Par.e k t))
        (column (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1)) ∧
      AgreeOn (compose ms '' Y) Y (column x0 (x0 + edgeB k t 1) ∪
        column (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1))ᶜ := by
  obtain ⟨C1, hC1, hR⟩ := exchange_rows h22b
  obtain ⟨C2, hC2, hS⟩ := Edge_swap_cols h22a
  refine ⟨2 ^ 23 * C1 + 128 * C2 + 1, by linarith, fun k t hk x0 X0 Y hX0 hx0 hx1 hY1 hY2 => ?_⟩
  -- the scales
  have hW := Edge_w_pos k t
  have he0 : 0 < Par.e k t := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have he1 : Par.e k t * ((2 ^ (t + 9 * k + 168) : ℕ) : ℝ) = 1 := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]; push_cast
    field_simp <;> ring
  have hb1 : ((2 ^ (147 + 5 * k) : ℕ) : ℝ) * (Par.e k t / 2) = edgeB k t 1 := by
    rw [Edge_B_eq]; simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast; field_simp; ring
  have hρu : (2 : ℝ) ^ (169 + 7 * k) * (Par.e k t / 2) = Par.rho k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; field_simp; ring
  have hHu : Par.H k t = 2 * ((2 ^ (168 + 8 * k) : ℕ) : ℝ) * (Par.e k t / 2) := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast; field_simp; ring
  have hnr1 : (2 : ℝ) ^ (169 + 7 * k) * (Par.e k t / 2) * ((2 ^ (t + 2 * k) : ℕ) : ℝ) = 1 := by
    rw [hρu]; simp only [Par.rho, Par.H, Par.m, one_div, inv_pow]; push_cast
    field_simp <;> ring
  have h2u : (2 : ℝ) ^ (148 + 5 * k) * (Par.e k t / 2) = 2 * edgeB k t 1 := by
    rw [← hb1]; push_cast; ring
  have hnr2 : ((2 ^ (t + 4 * k + 21) : ℕ) : ℝ) * ((2 : ℝ) ^ (148 + 5 * k) * (Par.e k t / 2)) = 1 := by
    rw [h2u, Edge_B_eq]; simp only [Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]; push_cast
    field_simp <;> ring
  have hle : 2 ^ (147 + 5 * k) ≤ 2 ^ (169 + 7 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM1 : ((2 ^ (169 + 7 * k) - 2 ^ (147 + 5 * k) : ℕ) : ℝ) * (Par.e k t / 2) =
      Par.rho k t - edgeB k t 1 := by
    rw [Nat.cast_sub hle, sub_mul, ← hb1, ← hρu]; push_cast; ring
  have hAM : 2 ^ (147 + 5 * k) ≤ 2 ^ (169 + 7 * k) - 2 ^ (147 + 5 * k) :=
    Nat.le_sub_of_add_le (by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hMA : 2 ^ (169 + 7 * k) - 2 ^ (147 + 5 * k) + 2 ^ (147 + 5 * k) ≤ 2 ^ (169 + 7 * k) :=
    (Nat.sub_add_cancel hle).le
  have hbW : edgeB k t 1 ≤ Par.w k t := Edge_B_le k t 1 (by omega)
  have hb0 : 0 < edgeB k t 1 := by rw [Edge_B_eq]; have := Edge_m_pos k; positivity
  have h2b : 2 * edgeB k t 1 ≤ Par.rho k t := by
    have hp : (2 : ℝ) * 2 ^ (147 + 5 * k) ≤ 2 ^ (169 + 7 * k) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_right hp (half_pos he0).le
    rw [← hb1, ← hρu]; push_cast; linarith
  have heW : Par.e k t ≤ Par.w k t := by
    have hK : (1 : ℝ) ≤ Par.K k ^ 6 := one_le_pow₀ (by
      simp only [Par.K, Par.m]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    exact div_le_self hW.le hK
  have hL1 : (1 : ℝ) ≤ (Par.Lambda k : ℝ) := by
    simp only [Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsq : Real.sqrt (2 * ((2 ^ (147 + 5 * k) : ℕ) : ℝ) * 2 ^ (169 + 7 * k) * (Par.e k t / 2) ^ 2) ≤
      2 ^ 14 * Par.w k t := by
    have hx : 2 * ((2 ^ (147 + 5 * k) : ℕ) : ℝ) * 2 ^ (169 + 7 * k) * (Par.e k t / 2) ^ 2 =
        8 * (Par.rho k t * edgeDelta k t) := by
      rw [show 2 * ((2 ^ (147 + 5 * k) : ℕ) : ℝ) * 2 ^ (169 + 7 * k) * (Par.e k t / 2) ^ 2 =
        2 * (((2 ^ (147 + 5 * k) : ℕ) : ℝ) * (Par.e k t / 2)) *
          ((2 : ℝ) ^ (169 + 7 * k) * (Par.e k t / 2)) by ring, hb1, hρu]
      simp only [edgeB]; ring
    rw [hx, Edge_rho_delta]
    calc Real.sqrt (8 * (2 ^ 24 * Par.w k t ^ 2)) ≤ Real.sqrt ((2 ^ 14 * Par.w k t) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Par.w k t)])
      _ = 2 ^ 14 * Par.w k t := Real.sqrt_sq (by positivity)
  obtain ⟨f, -, hfX⟩ := Edge_band_const hX0 (half_pos he0) (by positivity : 0 < 2 ^ (168 + 8 * k)) hHu
  -- (1) the exchange of rows between the first column and `T`
  obtain ⟨ms1, hv1, hc1, hfix1, o1, o2, o3⟩ := hR (169 + 7 * k) (2 ^ (147 + 5 * k))
    (2 ^ (169 + 7 * k) - 2 ^ (147 + 5 * k)) (2 ^ (t + 2 * k)) (Par.e k t / 2) x0 X0 Y
    (fun j => f j = 1) (by omega) (half_pos he0) hAM hMA hx0 (by rw [hρu]; linarith) hnr1 hfX
    (by rw [hb1]; exact hY1)
    (by rw [hM1, hb1]; exact Edge_agree_mono hY2 (Edge_column_mono (by linarith) (by linarith)))
  have two_e : 2 * (Par.e k t / 2) = Par.e k t := by ring
  rw [hb1, two_e] at o1
  rw [hM1, hb1, two_e] at o2
  rw [hb1, hM1] at o3
  rw [hρu] at hfix1 hc1
  -- (2) the exchange of `T` and the second column
  obtain ⟨ms2, hv2, hc2, hfix2, hs⟩ := hS (148 + 5 * k) (2 ^ (147 + 5 * k)) (2 ^ (t + 4 * k + 21))
    (Par.e k t / 2) (x0 + Par.rho k t - edgeB k t 1) (by omega) (by ring) (half_pos he0)
    (by linarith) (by rw [h2u]; linarith) hnr2
  obtain ⟨s1, s2, s3⟩ := hs (compose ms1 '' Y)
  rw [hb1] at s1 s2
  rw [h2u] at s3 hfix2 hc2 hnr2
  -- (3) the shift of the second column by `e/2`, and the image
  have himg : compose (ms1 ++ ms2 ++ [Move.shift (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1)
      (Par.e k t / 2)]) '' Y = (Move.shift (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1)
      (Par.e k t / 2)).map '' (compose ms2 '' (compose ms1 '' Y)) := by
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    funext z
    rw [compose_append, compose_append]
    rfl
  obtain ⟨g1, g2, g3⟩ := Edge_c1_ae hX0 (up_mem_stripes he1) hx0 hb0 h2b hx1 hY2 o1 o2 o3 s1 s2 s3
  -- the cost
  have hcρ : ((2 ^ (t + 2 * k) : ℕ) : ℝ) * Par.rho k t = 1 := by
    have := hnr1; rw [hρu] at this; linarith
  have hN1 : ((169 + 7 * k : ℕ) : ℝ) ≤ 8 * (Par.Lambda k : ℝ) := by
    exact_mod_cast (by simp only [Par.Lambda]; omega : 169 + 7 * k ≤ 8 * Par.Lambda k)
  have hN2 : ((148 + 5 * k : ℕ) : ℝ) ≤ 8 * (Par.Lambda k : ℝ) := by
    exact_mod_cast (by simp only [Par.Lambda]; omega : 148 + 5 * k ≤ 8 * Par.Lambda k)
  have key1 : ∀ c N S : ℝ, c * Par.rho k t = 1 → 0 ≤ N → N ≤ 8 * (Par.Lambda k : ℝ) → 0 ≤ S →
      S ≤ 2 ^ 14 * Par.w k t →
      c * (C1 * N ^ 3 * Par.rho k t * S) ≤ 2 ^ 23 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
    intro c N S hc hN0 hN hS0 hS
    calc c * (C1 * N ^ 3 * Par.rho k t * S) = C1 * N ^ 3 * S * (c * Par.rho k t) := by ring
      _ = C1 * N ^ 3 * S := by rw [hc, mul_one]
      _ ≤ C1 * (8 * (Par.Lambda k : ℝ)) ^ 3 * (2 ^ 14 * Par.w k t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN 3) hC1.le) hS hS0
            (mul_nonneg hC1.le (by positivity))
      _ = 2 ^ 23 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by ring
  have key2 : ∀ c N : ℝ, c * (2 * edgeB k t 1) = 1 → 0 ≤ N → N ≤ 8 * (Par.Lambda k : ℝ) →
      c * (C2 * N ^ 2 * (2 * edgeB k t 1) ^ 2) ≤
        128 * C2 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
    intro c N hc hN0 hN
    have hΛ : (Par.Lambda k : ℝ) ^ 2 ≤ (Par.Lambda k : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    calc c * (C2 * N ^ 2 * (2 * edgeB k t 1) ^ 2) =
          C2 * N ^ 2 * (2 * edgeB k t 1) * (c * (2 * edgeB k t 1)) := by ring
      _ = C2 * N ^ 2 * (2 * edgeB k t 1) := by rw [hc, mul_one]
      _ ≤ C2 * (8 * (Par.Lambda k : ℝ)) ^ 2 * (2 * Par.w k t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN 2) hC2.le) (by linarith)
            (by linarith) (mul_nonneg hC2.le (by positivity))
      _ = 128 * C2 * Par.w k t * (Par.Lambda k : ℝ) ^ 2 := by ring
      _ ≤ 128 * C2 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hΛ (mul_nonneg (mul_nonneg (by norm_num) hC2.le) hW.le)
  have hcost1 := hc1.trans (key1 _ _ _ hcρ (Nat.cast_nonneg _) hN1 (Real.sqrt_nonneg _) hsq)
  have hcost2 := hc2.trans (key2 _ _ hnr2 (Nat.cast_nonneg _) hN2)
  have hWΛ : Par.w k t ≤ Par.w k t * (Par.Lambda k : ℝ) ^ 3 :=
    le_mul_of_one_le_right hW.le (one_le_pow₀ hL1)
  refine ⟨ms1 ++ ms2 ++ [Move.shift (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1)
    (Par.e k t / 2)], fun μ h => ?_, ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · exact (hv1 μ h).2
    · exact (hv2 μ h).2
    · simp only [Move.Valid]; constructor <;> linarith
  · rw [totalCost_append, totalCost_append]
    have h3 : totalCost [Move.shift (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1)
        (Par.e k t / 2)] = Par.e k t := by
      simp only [totalCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Move.cost]
      rw [abs_of_pos (half_pos he0)]; ring
    rw [h3]
    have hsplit : (2 ^ 23 * C1 + 128 * C2 + 1) * Par.w k t * (Par.Lambda k : ℝ) ^ 3 =
        2 ^ 23 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 +
          128 * C2 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 + Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
      ring
    rw [hsplit]
    linarith
  · rw [compose_append, compose_append]
    show (Move.shift (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1) (Par.e k t / 2)).map
      (compose ms2 (compose ms1 z)) = z
    rw [hfix1 z fun h => hz (Edge_column_mono le_rfl (by linarith) h),
      hfix2 z fun h => hz (Edge_column_mono (by linarith) (by linarith) h)]
    have hz3 : z ∉ column (x0 + Par.rho k t) (x0 + Par.rho k t + edgeB k t 1) := fun h =>
      hz (Edge_column_mono (by linarith) le_rfl h)
    simp [Move.map, hz3]
  · rw [himg]; exact g1
  · rw [himg]; exact g2
  · rw [himg]; exact g3

end TwoThirds
