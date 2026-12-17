import TwoThirds.CostArith
import TwoThirds.Sec4_Arith
import TwoThirds.Sec4_TrimRows
import TwoThirds.Sec4_Exterior

/-!
# Preparing the two halves of a retired cell

Swap the rows of height `e_t/2` on which the left half has the wrong color, then shift
the right half down by `e_t/2`. Both halves now agree with `A_{e_t}`, so they can be
finished by the two `t + Q` calls. The central finished column is preserved.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

private theorem Sec4_natMultiple {u B : ℝ} (hu : 0 < u) (hB : 0 ≤ B)
    (h : Sec4_Mul u B) : ∃ n : ℕ, B = n * u := by
  obtain ⟨j, hj⟩ := h
  have hreal : (0 : ℝ) ≤ j := nonneg_of_mul_nonneg_left (hj ▸ hB) hu
  have hj0 : (0 : ℤ) ≤ j := by exact_mod_cast hreal
  lift j to ℕ using hj0
  exact ⟨j, by simpa only [Int.cast_natCast] using hj⟩

private theorem Sec4_trimGrid (k t : ℕ) :
    (2 : ℝ) ^ (7 * Par.Lambda k + 1) * (Par.e k t / 2) = Par.rho k t := by
  rw [Sec4_e_pow, Sec4_rho_pow, Sec4_half_pow, Par.Lambda]
  rw [show t + 9 * k + 168 + 1 = (7 * (24 + k) + 1) + (t + 2 * k) by omega, pow_add]
  field_simp
  simp only [pow_add, pow_one]

private theorem Sec4_trimStripeGrid (k t : ℕ) {b : ℝ}
    (hb : Sec4_Mul (Par.w k t) b) (hb0 : 0 ≤ b) (hb1 : b ≤ Par.rho k t / 16) :
    ∃ A M : ℕ,
      A • (Par.e k t / 2) = Par.rho k t / 2 - b ∧
      M • (Par.e k t / 2) = Par.rho k t / 2 + b ∧
      A ≤ M ∧ M + A = 2 ^ (7 * Par.Lambda k + 1) := by
  let u := Par.e k t / 2
  have hu : 0 < u := div_pos (Sec4_e_pos k t) (by norm_num)
  have he : Sec4_Mul u (Par.e k t) := ⟨2, by dsimp [u]; push_cast; ring⟩
  have hw := he.trans (Sec4_e_w k t)
  have hρ := hw.trans (Sec4_w_rho k t)
  have huρ : (2 : ℝ) ^ (7 * Par.Lambda k + 1) * u = Par.rho k t := Sec4_trimGrid k t
  obtain ⟨A, hA⟩ := Sec4_natMultiple hu (by linarith [Sec4_rho_pos k t]) (hρ.sub (hw.trans hb))
  obtain ⟨M, hM⟩ := Sec4_natMultiple hu (by linarith [Sec4_rho_pos k t]) (hρ.add (hw.trans hb))
  have hAM : (A : ℝ) ≤ M := le_of_mul_le_mul_right (by linarith) hu
  refine ⟨A, M, by simpa [nsmul_eq_mul] using hA.symm, by simpa [nsmul_eq_mul] using hM.symm,
    by exact_mod_cast hAM, ?_⟩
  have hs : ((M : ℝ) + A) * u = (2 : ℝ) ^ (7 * Par.Lambda k + 1) * u := by
    rw [huρ]
    linarith
  exact_mod_cast (mul_right_cancel₀ hu.ne' hs)

theorem Sec4_shift_to_rows {H x y : ℝ} {N : ℕ} (hHN : H * (N : ℝ) = 1)
    (X : Set TwoTorus) (hX : AgreeOn X (stripes H)ᶜ (column x y)) :
    AgreeOn (compose [Move.shift x y (H / 2)] '' X) (stripes H) (column x y) ∧
      AgreeOn (compose [Move.shift x y (H / 2)] '' X) X (column x y)ᶜ := by
  classical
  let p : UnitAddCircle → Prop := fun a => ∃ u ∈ Icc x y, (u : UnitAddCircle) = a
  have hmap (z : TwoTorus) : compose [Move.shift x y (H / 2)] z =
      if p z.1 then down (H / 2) z else z := by
    rfl
  rw [image_eq_of_ite p (H / 2) hmap]
  constructor
  · apply Edge_agree_of_ae
    have hy := Edge_ae_add (pt 0 (H / 2)) (Edge_ae_of_agree hX)
    filter_upwards [hy] with z hz hzC
    have he : z + pt 0 (H / 2) = up (H / 2) z := by
      apply Prod.ext <;> simp [pt, up]
    rw [he] at hz
    have hzC' : up (H / 2) z ∈ column x y := hzC
    change ((if p z.1 then up (H / 2) z else z) ∈ X) ↔ z ∈ stripes H
    rw [if_pos (show p z.1 from hzC), hz hzC', mem_compl_iff, up_mem_stripes hHN]
    simp
  · exact Edge_agree_of_ae (Filter.Eventually.of_forall fun z hz => by
      change (if p z.1 then up (H / 2) z else z) ∈ X ↔ z ∈ X
      rw [if_neg (show ¬ p z.1 from hz)])

/-- The row-exchange and shift at the start of `finish_t(Z)`. -/
theorem Sec4_prepareTrimCell (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ (k t : ℕ) (x b : ℝ) (Y : Set TwoTorus) (flip : Bool),
      0 ≤ x → x + Par.rho k t ≤ 1 →
      Sec4_Mul (Par.w k t) b → 0 ≤ b → b ≤ Par.rho k t / 16 →
      let B := Par.rho k t / 2 - b
      let x' := x + Par.rho k t / 2 + b
      let L := column x (x + B)
      let R := column x' (x + Par.rho k t)
      let P := if flip then (stripes (Par.H k t))ᶜ else stripes (Par.H k t)
      AgreeOn Y P L → AgreeOn Y Pᶜ R →
      ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
        totalCost ms ≤ C * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t ∧
        Sec4_Exterior x (x + Par.rho k t) 0 ms ∧
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) L ∧
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) R ∧
        AgreeOn (compose ms '' Y) Y (L ∪ R)ᶜ := by
  classical
  obtain ⟨C, hC, hrows⟩ := Sec4_exchange_trim_rows h22a
  refine ⟨64 * C + 1, by linarith, ?_⟩
  intro k t x b Y flip hx hx1 hb hb0 hb1 B x' L R P hL hR
  let u := Par.e k t / 2
  let n := 7 * Par.Lambda k + 1
  let nr : ℕ := 2 ^ (t + 2 * k)
  let N : ℕ := 2 ^ (8 * k + 168)
  have hu : 0 < u := div_pos (Sec4_e_pos k t) (by norm_num)
  have hr : 0 < Par.rho k t := Sec4_rho_pos k t
  have hhalf : 2 * u = Par.e k t := by dsimp [u]; ring
  have hgrid : (2 : ℝ) ^ n * u = Par.rho k t := Sec4_trimGrid k t
  have hnr : Par.rho k t * (nr : ℝ) = 1 := by
    simp only [nr, Sec4_rho_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hN : 2 * (N : ℝ) * u = Par.H k t := by
    rw [mul_right_comm, hhalf]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, Sec4_e_pow, Sec4_H_pow]
    rw [show t + 9 * k + 168 = (8 * k + 168) + (t + k) by omega, pow_add]
    field_simp
  have heN : Par.e k t * ((2 ^ (t + 9 * k + 168) : ℕ) : ℝ) = 1 := by
    rw [Sec4_e_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  obtain ⟨A, M, hA, hM, hAM, hcap⟩ := Sec4_trimStripeGrid k t hb hb0 hb1
  have hA : (A : ℝ) * u = B := by simpa [u, B, nsmul_eq_mul] using hA
  have hM : (M : ℝ) * u = Par.rho k t / 2 + b := by simpa [u, nsmul_eq_mul] using hM
  let col : ℕ → Prop := fun j => if flip then j / N % 2 ≠ 0 else j / N % 2 = 0
  have hcol (j : ℕ) (z : TwoTorus) (h0 : j * u < rep z.2) (h1 : rep z.2 < j * u + u) :
      z ∈ P ↔ col j := by
    have he := Edge_stripes_band hu j N (by dsimp [N]; positivity) z h0 h1
    rw [hN] at he
    cases flip <;> simp [P, col, he]
  have hx'M : x + M * u = x' := by rw [hM]; dsimp [x']; ring
  have hx'B : x' + B = x + Par.rho k t := by dsimp [x', B]; ring
  have hL' : AgreeOn Y P (column x (x + A * u)) := by simpa only [hA] using hL
  have hR' : AgreeOn Y Pᶜ (column (x + M * u) (x + M * u + A * u)) := by
    simpa only [hA, hx'M, hx'B] using hR
  obtain ⟨ms, hv, hc, hfix, hl, hr', ho⟩ := hrows n A M nr u x P Y col (by dsimp [n]; omega)
    hu hAM hcap.le hx (by rw [hgrid]; exact hx1) (by rw [hgrid]; exact hnr) hcol hL' hR'
  simp only [hgrid] at hc hfix
  simp only [hA, hx'M, hx'B, hhalf] at hl hr' ho
  let sh := Move.shift x' (x + Par.rho k t) (Par.e k t / 2)
  have hx'0 : 0 ≤ x' := by dsimp [x']; linarith
  have hx'y : x' ≤ x + Par.rho k t := by dsimp [x']; linarith
  have hsh : sh.Valid := ⟨hx'y, by linarith⟩
  have hshfix : Sec4_Exterior x' (x + Par.rho k t) 0 [sh] := by
    apply Sec4_Exterior.of_fix hx'0 hx1
    intro z hz
    simp [sh, compose_cons, compose_nil, Move.map, hz]
  obtain ⟨hsr, hso⟩ := Sec4_shift_to_rows heN (compose ms '' Y) hr'
  have hxB : x + B ≤ x' := by dsimp [B, x']; linarith
  have hsl := hshfix.agreeLeft (fun μ hm => by simpa [List.mem_singleton.mp hm] using hsh)
    hx hxB (hx'y.trans hx1) hl
  have hsouter := (hshfix.enlarge (show x ≤ x' by dsimp [x']; linarith) le_rfl)
  refine ⟨ms ++ [sh], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hm
    rcases List.mem_append.mp hm with h | h
    · exact (hv μ h).2
    · simpa only [List.mem_singleton.mp h] using hsh
  · rw [totalCost_append, totalCost_cons, totalCost_nil]
    have hcostsh : sh.cost = Par.e k t := by
      change 2 * |Par.e k t / 2| = Par.e k t
      rw [abs_of_pos (div_pos (Sec4_e_pos k t) (by norm_num : (0 : ℝ) < 2))]
      ring
    rw [hcostsh]
    have hc' : totalCost ms ≤ C * (n : ℝ) ^ 2 * Par.rho k t := by
      have he : (nr : ℝ) * (C * (n : ℝ) ^ 2 * Par.rho k t ^ 2) =
          C * (n : ℝ) ^ 2 * Par.rho k t := by
        linear_combination (C * (n : ℝ) ^ 2 * Par.rho k t) * hnr
      rwa [he] at hc
    have hn : (n : ℝ) ≤ 8 * (Par.Lambda k : ℝ) := by
      dsimp [n]
      push_cast
      linarith [Cost_one_le_Lambda k]
    have hc'' : C * (n : ℝ) ^ 2 * Par.rho k t ≤
        64 * C * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) (mul_nonneg hC.le hr.le)]
    have her : Par.e k t ≤ Par.rho k t := by
      rw [Sec4_e_pow, Sec4_rho_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (Cost_one_le_Lambda k) (n := 2)) hr.le]
  · simpa only [add_zero] using (Sec4_Exterior.of_fix hx hx1 hfix).append hsouter
  · rwa [← Set.image_comp, show compose [sh] ∘ compose ms = compose (ms ++ [sh]) from
      funext fun z => (compose_append _ _ z).symm] at hsl
  · rwa [← Set.image_comp, show compose [sh] ∘ compose ms = compose (ms ++ [sh]) from
      funext fun z => (compose_append _ _ z).symm] at hsr
  · have hso' : AgreeOn (compose [sh] '' (compose ms '' Y)) (compose ms '' Y) (L ∪ R)ᶜ := by
      unfold AgreeOn at hso ⊢
      apply measure_mono_null _ hso
      intro z hz
      exact ⟨hz.1, fun h => hz.2 (Or.inr h)⟩
    have he := Edge_agree_trans hso' ho
    rwa [← Set.image_comp, show compose [sh] ∘ compose ms = compose (ms ++ [sh]) from
      funext fun z => (compose_append _ _ z).symm] at he

end TwoThirds
