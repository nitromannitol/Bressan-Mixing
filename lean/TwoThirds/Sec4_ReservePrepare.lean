import TwoThirds.Sec4_ReserveRows
import TwoThirds.Sec4_ReserveScales
import TwoThirds.Sec4_TrimCell
import TwoThirds.Sec4_Finish

/-!
# Preparing the reserves

After the selected rows of the reserves are exchanged, a shift by `g` makes the
right reserve agree with the same rows as the left. Refining both columns produces
`A_e`. The completed preparations preserve the rest of the input.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- A completed program fixing the exterior of a column preserves every set there. -/
theorem Sec4_agree_outside_fixed {f : TwoTorus → TwoTorus} {E X : Set TwoTorus}
    (hf : AeBij f) (hE : MeasurableSet E) (hfix : ∀ z ∉ E, f z = z) :
    AgreeOn (f '' X) X Eᶜ := by
  have hsub : Eᶜ ⊆ f ⁻¹' Eᶜ := by
    intro z hz
    change f z ∉ E
    rwa [hfix z hz]
  have hnull := hf.2 _ (null_preimage_diff hf.1 hE.compl hsub)
  apply measure_mono_null _ hnull
  intro z hz
  obtain ⟨hzd, hzE⟩ := hz
  rcases Set.mem_symmDiff.mp hzd with ⟨⟨w, hw, rfl⟩, hw'⟩ | ⟨hzX, hzF⟩
  · refine ⟨w, ⟨hzE, ?_⟩, rfl⟩
    exact fun h => hw' (by rwa [hfix w h])
  · exact (hzF ⟨z, hzX, hfix z hzE⟩).elim

theorem Sec4_reserves_two_g_inv_nat {k t : ℕ} (hk : 5 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ (2 * Par.g k t) * N = 1 := by
  obtain ⟨m, hm, h⟩ := Sec4_g_divides_H_quarter (t := t) hk
  let n : ℕ := 2 ^ (t + k + 1)
  have hn : 1 ≤ n := by dsimp [n]; exact Nat.one_le_two_pow
  have hnH : (n : ℝ) * (Par.H k t / 2) = 1 := by
    dsimp [n]
    rw [Nat.cast_pow, Nat.cast_ofNat, Sec4_H_pow, Sec4_half_pow]
    field_simp
  refine ⟨m * n, by exact Nat.mul_pos hm hn, ?_⟩
  push_cast
  linear_combination (n : ℝ) * h + hnH

/-- The row and cell preparation of the pair of reserves before its left reserve is
finished. The net program fixes every point outside the span of the two reserves
and preserves the image off the reserves. -/
theorem Sec4_prepareReservePair (h21 : lemma_2_1_statement) {k t : ℕ} (hk : 5 ≤ k)
    {x d : ℝ} (hx : 0 ≤ x) (hxd : x + d + Par.g k t ≤ 1) (hd : Par.g k t ≤ d)
    (flip : Bool) (Y : Set TwoTorus) :
    let L := column x (x + Par.g k t)
    let R := column (x + d) (x + d + Par.g k t)
    let P := Sec4_orient flip (stripes (Par.H k t / 2))
    AgreeOn Y P L → AgreeOn Y Pᶜ R →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 50 * (Par.Lambda k : ℝ) * d ∧
      Sec4_Exterior x (x + d + Par.g k t) 0 ms ∧
      AgreeOn (compose ms '' Y) (stripes (Par.e k t)) L ∧
      AgreeOn (compose ms '' Y) (stripes (Par.e k t)) R ∧
      AgreeOn (compose ms '' Y) Y (L ∪ R)ᶜ := by
  intro L R P hL hR
  let g := Par.g k t
  have hg : 0 < g := Sec4_g_pos k t
  have hβ : x + g ≤ x + d := by linarith
  have hL₁ : x + g ≤ 1 := by linarith
  have hR₀ : 0 ≤ x + d := by linarith
  have hN := Sec4_g_inv_nat hk (t := t)
  obtain ⟨m, hm, hmg⟩ := Sec4_g_divides_H_quarter (t := t) hk
  have hL' : AgreeOn Y (Sec4_orient flip (stripes (2 * (m : ℝ) * g))) L := by rwa [hmg]
  have hR' : AgreeOn Y (Sec4_orient flip (stripes (2 * (m : ℝ) * g)))ᶜ R := by rwa [hmg]
  obtain ⟨a, hva, hca, hfa, haL, haR, haO⟩ :=
    Sec4_exchangeReserveRows h21 hg hN hm hd hx hxd flip Y hL' hR'
  have hVa : ∀ μ ∈ a, μ.Valid := fun μ hμ => (hva μ hμ).2
  obtain ⟨N, hN₁, hNg⟩ := Sec4_reserves_two_g_inv_nat (t := t) hk
  obtain ⟨n, _, hnΛ, he⟩ := Sec4_reserve_refine_exp (t := t) hk
  have hborn : 1 / (N : ℝ) = 2 * g := by
    rw [div_eq_iff (by exact_mod_cast (show N ≠ 0 by omega))]
    exact hNg.symm
  let Z := compose a '' Y
  let sh := Move.shift (x + d) (x + d + g) g
  have hshN : 2 * g / 2 = g := by ring
  have hvSh : sh.Valid := by
    change x + d ≤ x + d + g ∧ x + d + g ≤ x + d + 1
    constructor <;> linarith
  have hshV : ∀ μ ∈ [sh], μ.Valid := fun μ h => by simpa only [List.mem_singleton.mp h] using hvSh
  have hshfix : ∀ z ∉ R, compose [sh] z = z := by
    intro z hz
    simp [sh, compose_cons, compose_nil, Move.map, show z ∉ column (x + d) (x + d + g) from hz]
  have hEs := Sec4_Exterior.of_fix hR₀ hxd hshfix
  obtain ⟨hZr, hZo⟩ := Sec4_shift_to_rows hNg Z haR
  rw [hshN] at hZr hZo
  let Z' := compose [sh] '' Z
  have hZl : AgreeOn Z' (stripes (2 * g)) L :=
    hEs.agreeLeft hshV hx hβ (by linarith) haL
  obtain ⟨l, hvL, hcL, hfL, haL'⟩ := refine_iter hN₁ hx hg hL₁ n
  obtain ⟨r, hvR, hcR, hfR, haR'⟩ := refine_iter hN₁ hR₀ hg hxd n
  rw [hborn, ← he] at hcL hcR haL' haR'
  have hVl : ∀ μ ∈ l, μ.Valid := fun μ h => (hvL μ h).2
  have hVr : ∀ μ ∈ r, μ.Valid := fun μ h => (hvR μ h).2
  have hEl := Sec4_Exterior.of_fix hx hL₁ hfL
  have hEr := Sec4_Exterior.of_fix hR₀ hxd hfR
  have hLb := Edge_agree_trans (Edge_agree_image (compose_aeBij' l hVl) hfL hZl) haL'
  have hRb := hEl.agreeRight hVl (by linarith) hβ hxd hZr
  rw [Edge_up_zero] at hRb
  have hRc := Edge_agree_trans (Edge_agree_image (compose_aeBij' r hVr) hfR hRb) haR'
  have hLc := hEr.agreeLeft hVr hx hβ (by linarith) hLb
  have hLo := Sec4_agree_outside_fixed (X := Z') (compose_aeBij' l hVl) (measurableSet_column x (x + g)) hfL
  have hRo := Sec4_agree_outside_fixed (X := compose l '' Z') (compose_aeBij' r hVr) (measurableSet_column (x + d) (x + d + g)) hfR
  have hsubL : (L ∪ R)ᶜ ⊆ Lᶜ := fun _ hz hn => hz (Or.inl hn)
  have hsubR : (L ∪ R)ᶜ ⊆ Rᶜ := fun _ hz hn => hz (Or.inr hn)
  have hfinal := Edge_agree_trans (Edge_agree_mono hRo hsubR)
    (Edge_agree_trans (Edge_agree_mono hLo hsubL)
      (Edge_agree_trans (Edge_agree_mono hZo hsubR) haO))
  refine ⟨((a ++ [sh]) ++ l) ++ r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    simp only [List.mem_append] at hμ
    rcases hμ with ((h | h) | h) | h
    · exact hVa μ h
    · exact hshV μ h
    · exact hVl μ h
    · exact hVr μ h
  · simp only [totalCost_append, totalCost_cons, totalCost_nil, add_zero]
    have hshcost : sh.cost = 2 * g := by
      change 2 * |g| = 2 * g
      rw [abs_of_pos hg]
    rw [hshcost]
    have hΛ := Cost_one_le_Lambda k
    have hnΛ' : (n : ℝ) ≤ 7 * Par.Lambda k := by exact_mod_cast hnΛ
    have hnG := mul_le_mul_of_nonneg_right hnΛ' hg.le
    have hgD := mul_le_mul_of_nonneg_left hd (show 0 ≤ (Par.Lambda k : ℝ) by linarith)
    have hΛD := mul_le_mul_of_nonneg_right hΛ (hg.le.trans hd)
    nlinarith [Sec4_e_pos k t]
  · have hEa := Sec4_Exterior.of_fix hx hxd hfa
    simpa only [add_zero] using ((hEa.append (hEs.enlarge (by linarith) le_rfl)).append
      (hEl.enlarge le_rfl (by linarith))).append (hEr.enlarge (by linarith) le_rfl)
  · simp only [Sec4_compose_append_image]
    exact hLc
  · simp only [Sec4_compose_append_image]
    exact hRc
  · simp only [Sec4_compose_append_image]
    exact hfinal

end TwoThirds
