import TwoThirds.EdgeStep1Cols
import TwoThirds.EdgeStep3Ex

/-! # Lemma 3.1, Step 3: the preparation of the two arms (tex 296).

"The two arms now carry opposite patterns, since the right one has moved down by `H/2`, so we can
prepare both as in Step 1." At the core `[κ, κ + w]` the left arm `[κ − w, κ]` carries `X0` and the
right arm `[κ + w, κ + 2w]` carries `X0ᶜ`. As in Step 1 (tex 274), the rows of height `e/2` are
exchanged between the two arms by Lemma 2.2(b) (`exchange_rows`), here in the squares of side `4w`
on `[κ − w, κ + 3w]`. Afterwards the left arm is `A_e` and the right arm is `A_eᶜ`. Then the right
arm is moved down by `e/2`, which makes it `A_e`.

These squares lie in `N`, so the extra exchange of the repair of tex 274 is not needed here. The
proved cost is `O(wΛ³)`, sufficient for Lemma 3.1. The paper gives the sharper local bound `O(wΛ²)`. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The shift of the right arm after the exchange of rows, a.e.: `A_e` on both arms, the set
elsewhere. -/
theorem Edge_arm_ae {e α β : ℝ} {cL Y Y1 : Set TwoTorus}
    (hup : ∀ w, up (e / 2) w ∈ stripes e ↔ w ∉ stripes e)
    (hdis : Disjoint cL (column α β))
    (o1 : AgreeOn Y1 (stripes e) cL) (o2 : AgreeOn Y1 (stripes e)ᶜ (column α β))
    (o3 : AgreeOn Y1 Y (cL ∪ column α β)ᶜ) :
    AgreeOn ((Move.shift α β (e / 2)).map '' Y1) (stripes e) cL ∧
      AgreeOn ((Move.shift α β (e / 2)).map '' Y1) (stripes e) (column α β) ∧
      AgreeOn ((Move.shift α β (e / 2)).map '' Y1) Y (cL ∪ column α β)ᶜ := by
  refine ⟨Edge_agree_of_ae ?_, Edge_agree_of_ae ?_, Edge_agree_of_ae ?_⟩
  · filter_upwards [Edge_ae_of_agree o1] with w h1 hw
    have n2 : w ∉ column α β := Set.disjoint_left.1 hdis hw
    rw [Edge_shift_image, or_iff_right (fun h => n2 h.1), and_iff_right n2, h1 hw]
  · filter_upwards [Edge_ae_up (e / 2) (Edge_ae_of_agree o2)] with w h2 hw
    rw [Edge_shift_image, or_iff_left (fun h => h.1 hw), and_iff_right hw, h2 hw, mem_compl_iff,
      hup, not_not]
  · filter_upwards [Edge_ae_of_agree o3] with w h3 hw
    have n2 : w ∉ column α β := fun h => hw (Or.inr h)
    rw [Edge_shift_image, or_iff_right (fun h => n2 h.1), and_iff_right n2, h3 hw]

/-- **The preparation of the two arms of the core `[κ, κ + w]` (tex 296).** The left arm carries
`X0 ∈ {A_H, A_Hᶜ}` and the right arm `X0ᶜ`. Afterwards both arms are `A_e` and the set is unchanged
elsewhere. Every point outside `[κ − w, κ + 3w]` is fixed. The cost is `O(wΛ³)`. -/
theorem Edge_arm_prep (h22b : lemma_2_2_b_statement) : ∃ C > (0 : ℝ), ∀ (k t : ℕ), 3 ≤ k →
    ∀ (κ : ℝ) (X0 : Set TwoTorus), (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    Par.w k t ≤ κ → κ + 3 * Par.w k t ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      totalCost ms ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (∀ z, z ∉ column (κ - Par.w k t) (κ + 3 * Par.w k t) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus, AgreeOn Y X0 (column (κ - Par.w k t) κ) →
        AgreeOn Y X0ᶜ (column (κ + Par.w k t) (κ + 2 * Par.w k t)) →
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (column (κ - Par.w k t) κ) ∧
        AgreeOn (compose ms '' Y) (stripes (Par.e k t))
          (column (κ + Par.w k t) (κ + 2 * Par.w k t)) ∧
        AgreeOn (compose ms '' Y) Y
          (column (κ - Par.w k t) κ ∪ column (κ + Par.w k t) (κ + 2 * Par.w k t))ᶜ := by
  obtain ⟨C1, hC1, hR⟩ := Edge_exchange_rows_uniform h22b
  refine ⟨1536 * C1 + 1, by linarith, fun k t hk κ X0 hX0 hκ0 hκ1 => ?_⟩
  -- the scales
  have hW := Edge_w_pos k t
  have he0 : 0 < Par.e k t := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have he1 : Par.e k t * ((2 ^ (t + 9 * k + 168) : ℕ) : ℝ) = 1 := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]; push_cast
    field_simp <;> ring
  have hWu : ((2 ^ (145 + 6 * k) : ℕ) : ℝ) * (Par.e k t / 2) = Par.w k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast; field_simp <;> ring
  have hMu : ((2 ^ (146 + 6 * k) : ℕ) : ℝ) * (Par.e k t / 2) = 2 * Par.w k t := by
    rw [← hWu]; push_cast; ring
  have h4 : (2 : ℝ) ^ (147 + 6 * k) * (Par.e k t / 2) = 4 * Par.w k t := by
    rw [← hWu]; push_cast; ring
  have hnr : (2 : ℝ) ^ (147 + 6 * k) * (Par.e k t / 2) * ((2 ^ (t + 3 * k + 22) : ℕ) : ℝ) = 1 := by
    rw [h4]; simp only [Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]; push_cast
    field_simp <;> ring
  have hHu : Par.H k t = 2 * ((2 ^ (168 + 8 * k) : ℕ) : ℝ) * (Par.e k t / 2) := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast; field_simp; ring
  have hAM : 2 ^ (145 + 6 * k) ≤ 2 ^ (146 + 6 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMA : 2 ^ (146 + 6 * k) + 2 ^ (145 + 6 * k) ≤ 2 ^ (147 + 6 * k) := by
    have a1 : 2 ^ (146 + 6 * k) = 2 ^ (145 + 6 * k) * 2 := by
      rw [show 146 + 6 * k = (145 + 6 * k) + 1 by ring, pow_succ]
    have a2 : 2 ^ (147 + 6 * k) = 2 ^ (145 + 6 * k) * 4 := by
      rw [show 147 + 6 * k = (145 + 6 * k) + 2 by ring, pow_add]; norm_num
    omega
  have hL1 : (1 : ℝ) ≤ (Par.Lambda k : ℝ) := by
    simp only [Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have heW : Par.e k t ≤ Par.w k t := by
    have hK : (1 : ℝ) ≤ Par.K k ^ 6 := one_le_pow₀ (by
      simp only [Par.K, Par.m]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    exact div_le_self hW.le hK
  obtain ⟨f, -, hfX⟩ := Edge_band_const hX0 (half_pos he0) (by positivity : 0 < 2 ^ (168 + 8 * k)) hHu
  -- (1) the exchange of rows between the two arms
  obtain ⟨ms1, hv1, hc1, hfix1, hrows⟩ := hR (147 + 6 * k) (2 ^ (145 + 6 * k))
    (2 ^ (146 + 6 * k)) (2 ^ (t + 3 * k + 22)) (Par.e k t / 2) (κ - Par.w k t) X0
    (fun j => f j = 1) (by omega) (half_pos he0) hAM hMA (by linarith) (by rw [h4]; linarith) hnr hfX
  rw [h4, show κ - Par.w k t + 4 * Par.w k t = κ + 3 * Par.w k t by ring] at hfix1
  -- (2) the shift of the right arm by `e/2`
  -- the cost
  have hN : ((147 + 6 * k : ℕ) : ℝ) ≤ 8 * (Par.Lambda k : ℝ) := by
    exact_mod_cast (by simp only [Par.Lambda]; omega : 147 + 6 * k ≤ 8 * Par.Lambda k)
  have hsq : Real.sqrt (2 * ((2 ^ (145 + 6 * k) : ℕ) : ℝ) * 2 ^ (147 + 6 * k) * (Par.e k t / 2) ^ 2) ≤
      3 * Par.w k t := by
    have hx : 2 * ((2 ^ (145 + 6 * k) : ℕ) : ℝ) * 2 ^ (147 + 6 * k) * (Par.e k t / 2) ^ 2 =
        8 * Par.w k t ^ 2 := by
      rw [show 2 * ((2 ^ (145 + 6 * k) : ℕ) : ℝ) * 2 ^ (147 + 6 * k) * (Par.e k t / 2) ^ 2 =
        2 * (((2 ^ (145 + 6 * k) : ℕ) : ℝ) * (Par.e k t / 2)) *
          ((2 : ℝ) ^ (147 + 6 * k) * (Par.e k t / 2)) by ring, hWu, h4]
      ring
    rw [hx]
    calc Real.sqrt (8 * Par.w k t ^ 2) ≤ Real.sqrt ((3 * Par.w k t) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Par.w k t)])
      _ = 3 * Par.w k t := Real.sqrt_sq (by positivity)
  have key : ∀ c N S : ℝ, (4 * Par.w k t) * c = 1 → 0 ≤ N → N ≤ 8 * (Par.Lambda k : ℝ) → 0 ≤ S →
      S ≤ 3 * Par.w k t →
      c * (C1 * N ^ 3 * (4 * Par.w k t) * S) ≤ 1536 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
    intro c N S hc hN0 hN' hS0 hS
    calc c * (C1 * N ^ 3 * (4 * Par.w k t) * S) = C1 * N ^ 3 * S * ((4 * Par.w k t) * c) := by ring
      _ = C1 * N ^ 3 * S := by rw [hc, mul_one]
      _ ≤ C1 * (8 * (Par.Lambda k : ℝ)) ^ 3 * (3 * Par.w k t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN' 3) hC1.le) hS hS0
            (mul_nonneg hC1.le (by positivity))
      _ = 1536 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by ring
  rw [h4] at hc1 hnr
  have hcost1 := hc1.trans (key _ _ _ hnr (Nat.cast_nonneg _) hN (Real.sqrt_nonneg _) hsq)
  have hWΛ : Par.w k t ≤ Par.w k t * (Par.Lambda k : ℝ) ^ 3 :=
    le_mul_of_one_le_right hW.le (one_le_pow₀ hL1)
  refine ⟨ms1 ++ [Move.shift (κ + Par.w k t) (κ + 2 * Par.w k t) (Par.e k t / 2)],
    fun μ h => ?_, ?_, fun z hz => ?_, fun Y hY1 hY2 => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (hv1 μ h).2
    · simp only [Move.Valid]; constructor <;> linarith
  · rw [totalCost_append]
    have h3 : totalCost [Move.shift (κ + Par.w k t) (κ + 2 * Par.w k t) (Par.e k t / 2)] =
        Par.e k t := by
      simp only [totalCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Move.cost]
      rw [abs_of_pos (half_pos he0)]; ring
    rw [h3]
    have hsplit : (1536 * C1 + 1) * Par.w k t * (Par.Lambda k : ℝ) ^ 3 =
        1536 * C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 + Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by
      ring
    rw [hsplit]
    linarith
  · rw [compose_append]
    show (Move.shift (κ + Par.w k t) (κ + 2 * Par.w k t) (Par.e k t / 2)).map (compose ms1 z) = z
    rw [hfix1 z hz]
    have hz3 : z ∉ column (κ + Par.w k t) (κ + 2 * Par.w k t) := fun h =>
      hz (Edge_column_mono (by linarith) (by linarith) h)
    simp [Move.map, hz3]
  · obtain ⟨o1, o2, o3⟩ := hrows Y
      (by rw [hWu, sub_add_cancel]; exact hY1)
      (by rw [hMu, hWu, show κ - Par.w k t + 2 * Par.w k t = κ + Par.w k t by ring,
          show κ + Par.w k t + Par.w k t = κ + 2 * Par.w k t by ring]; exact hY2)
    have two_e : 2 * (Par.e k t / 2) = Par.e k t := by ring
    rw [hWu, two_e, sub_add_cancel] at o1
    rw [hMu, hWu, two_e, show κ - Par.w k t + 2 * Par.w k t = κ + Par.w k t by ring,
      show κ + Par.w k t + Par.w k t = κ + 2 * Par.w k t by ring] at o2
    rw [hMu, hWu, sub_add_cancel, show κ - Par.w k t + 2 * Par.w k t = κ + Par.w k t by ring,
      show κ + Par.w k t + Par.w k t = κ + 2 * Par.w k t by ring] at o3
    have hdis : Disjoint (column (κ - Par.w k t) κ) (column (κ + Par.w k t) (κ + 2 * Par.w k t)) :=
      Set.disjoint_left.2 fun z h1 h2 => by
        obtain ⟨s, ⟨hs1, hs2⟩, e1⟩ := h1
        obtain ⟨s', ⟨hs1', hs2'⟩, e2⟩ := h2
        have := Edge_c1_inj (e1.trans e2.symm) (by linarith) (by linarith)
        linarith
    obtain ⟨g1, g2, g3⟩ := Edge_arm_ae (up_mem_stripes he1) hdis o1 o2 o3
    have himg : compose (ms1 ++ [Move.shift (κ + Par.w k t) (κ + 2 * Par.w k t) (Par.e k t / 2)]) '' Y =
        (Move.shift (κ + Par.w k t) (κ + 2 * Par.w k t) (Par.e k t / 2)).map '' (compose ms1 '' Y) := by
      rw [← Set.image_comp]
      congr 1
      funext z
      rw [compose_append]
      rfl
    rw [himg]
    exact ⟨g1, g2, g3⟩

end TwoThirds
