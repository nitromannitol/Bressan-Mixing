import TwoThirds.CollectMain

/-!
# Lemma 2.2(b) from Lemma 2.2(a): the collection and the theorem

Items 4 and 5 of report 01 (`.tex` line 183), on top of `TwoThirds.CollectMain` (which holds the
step `c < k` of the collection and the cost bounds; it reached the line limit).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

variable {x y S : ℝ} {n : ℕ}

/-- Item 4: the collection, by induction on `k` (`.tex` line 183). The tiles of `T` in the square
`(p, 2^k)` are moved into its lower left square of side `2^{clog 4 |T|}` at cost
`K₁ k n² 2^k u² √|T|`, with `K₁ = 80 + 16 C_a` and `u = S/2^n`. The one change of route: when
`clog 4 |T| ≥ k - 1`, (a) is applied to the whole square instead of recursing; its cost
`C_a k² (2^k u)²` is still `O(n² a)`, since then `(2^k)² ≤ 16 |T|`. -/
theorem Collect_col (hS : 0 < S) (hS1 : S ≤ 1) {Ca : ℝ} (hCa : 0 ≤ Ca) (hsub : Collect_SubP Ca)
    (k : ℕ) : Collect_ColP x y S n Ca k := by
  induction k with
  | zero =>
    intro p₁ p₂ T hp₁ hp₂ hT
    refine ⟨1, Collect_Good_mono hS (Collect_Good_one (p₁ := p₁) (p₂ := p₂) (L := 2 ^ 0) hS hS1)
      le_rfl le_rfl le_rfl le_rfl (by simp), fun ι hι => ?_⟩
    have a := hT ι hι
    have := Nat.one_le_two_pow (n := Nat.clog 4 T.card)
    rw [pow_zero] at a
    show Collect_inSq p₁ p₂ _ ι
    unfold Collect_inSq at a ⊢
    omega
  | succ k ih =>
    intro p₁ p₂ T hp₁ hp₂ hT
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · refine ⟨1, Collect_Good_mono hS
        (Collect_Good_one (p₁ := p₁) (p₂ := p₂) (L := 2 ^ (k + 1)) hS hS1)
        le_rfl le_rfl le_rfl le_rfl (by rw [h0]; simp), fun ι hι => ?_⟩
      rw [Finset.card_eq_zero.1 h0] at hι
      simp at hι
    by_cases hck : k ≤ Nat.clog 4 T.card
    · -- the case `c ≥ k`: (a) on the whole square
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hkn : k + 1 ≤ n := by
        by_contra h
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show n ≤ k by omega)
        have := Nat.one_le_two_pow (n := k)
        omega
      have h4 : (2 ^ Nat.clog 4 T.card) ^ 2 = 4 ^ Nat.clog 4 T.card := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hTsq : T.card ≤ (2 ^ (k + 1)) ^ 2 :=
        (Finset.card_le_card fun ι h => Finset.mem_filter.2 ⟨Finset.mem_univ _, hT ι h⟩).trans
          (Collect_card_square hp₁ hp₂).le
      obtain ⟨hle, -⟩ := Collect_clog (by omega : 1 ≤ T.card)
      obtain ⟨π, G, hm⟩ := Collect_into (x := x) (y := y) hS hS1 hsub T (m := k + 1)
        (A := min (2 ^ (k + 1)) (2 ^ Nat.clog 4 T.card)) hp₁ hp₂ (min_le_left _ _) hT (by
          rcases le_total (2 ^ (k + 1)) (2 ^ Nat.clog 4 T.card) with h | h
          · rw [min_eq_left h]
            exact hTsq
          · rw [min_eq_right h, h4]
            exact hle)
      refine ⟨π, Collect_Good_mono hS G le_rfl le_rfl le_rfl le_rfl ?_, fun ι hι => ?_⟩
      · obtain ⟨hD, -, -⟩ := Collect_D (by omega : 1 ≤ T.card)
        have hc2 : 2 ^ (k + 1) ≤ 2 * 2 ^ Nat.clog 4 T.card := by
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hck
          omega
        have hP : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 4 * √(T.card : ℝ) := by
          have : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * ((2 ^ Nat.clog 4 T.card : ℕ) : ℝ) := by
            exact_mod_cast hc2
          linarith
        exact Collect_cost_big hCa (Nat.cast_nonneg _) (by exact_mod_cast hkn)
          (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.cast_nonneg _) hP
      · have a := hm ι hι
        have := min_le_right (2 ^ (k + 1)) (2 ^ Nat.clog 4 T.card)
        unfold Collect_inSq at a ⊢
        omega
    · exact Collect_col_step hS hS1 hCa hsub ih T hp₁ hp₂ hT (by omega) (by omega)

/-- The cost of `lemma_2_2_b_of_a`: the collection, (a) on the collected square, and the undoing
of the collection. -/
theorem Collect_cost_final {Ca N P u s c D : ℝ} (hCa : 0 ≤ Ca) (hN : 1 ≤ N) (hs : 0 ≤ s)
    (hsP : s ≤ P) (hcN : c ^ 2 ≤ N ^ 2) (hD : c ^ 2 * D ^ 2 ≤ c ^ 2 * (4 * s ^ 2)) :
    (80 + 16 * Ca) * N * N ^ 2 * P * u ^ 2 * s + Ca * c ^ 2 * (D * u) ^ 2 +
        (80 + 16 * Ca) * N * N ^ 2 * P * u ^ 2 * s ≤
      (2 * (80 + 16 * Ca) + 4 * Ca) * N ^ 3 * (P * u) * (s * u) := by
  have h1 : s ^ 2 ≤ s * P := by nlinarith
  have hN2 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN3 : 0 ≤ N ^ 3 := pow_nonneg (by linarith) 3
  have e1 := mul_le_mul_of_nonneg_left hD (mul_nonneg hCa (sq_nonneg u))
  have e2 : c ^ 2 * (4 * s ^ 2) ≤ N ^ 3 * (4 * (s * P)) :=
    mul_le_mul (hcN.trans hN2) (by linarith) (by positivity) hN3
  have e2' := mul_le_mul_of_nonneg_left e2 (mul_nonneg hCa (sq_nonneg u))
  nlinarith [e1, e2']

/-- Item 5: Lemma 2.2(b) from Lemma 2.2(a) (`.tex` line 183): the tiles of `T` are collected, the
collected tiles are permuted by (a), and the collection is undone. -/
theorem lemma_2_2_b_of_a (ha : lemma_2_2_a_statement) : lemma_2_2_b_statement := by
  obtain ⟨Ca, hCa, hsub⟩ := Collect_Good_sub ha
  refine ⟨2 * (80 + 16 * Ca) + 4 * Ca, by linarith, ?_⟩
  intro n x y S σ T hn hS hS1 hσ
  have hcard2 : T.card ≤ (2 ^ n) ^ 2 := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]
    exact this
  have hcard : T.card ≤ 4 ^ n := by
    rw [show 4 ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact hcard2
  have hcn : Nat.clog 4 T.card ≤ n := (Nat.clog_le_iff_le_pow (by norm_num)).2 hcard
  have hc2 : 2 ^ Nat.clog 4 T.card ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hcn
  obtain ⟨π, Gπ, hπ⟩ := Collect_col (x := x) (y := y) hS hS1 hCa.le hsub n 0 0 T (by simp)
    (by simp) (fun ι _ => by
      unfold Collect_inSq
      have := ι.1.isLt
      have := ι.2.isLt
      omega)
  have Gσ' : Collect_Good x y S n 0 0 (2 ^ Nat.clog 4 T.card) _ (π * σ * π⁻¹) :=
    hsub _ hS hS1 (by omega) (by omega) (fun ι hι => by
      simp only [Equiv.Perm.mul_apply]
      have e2 : π (π⁻¹ ι) = ι := π.apply_symm_apply ι
      by_cases h : π⁻¹ ι ∈ T
      · have := hπ _ h
        rw [e2] at this
        exact absurd this hι
      · rw [hσ _ h, e2])
  have G := Collect_Good_mul hS hS1 (Collect_Good_mul hS hS1 Gπ
    (Collect_Good_mono hS Gσ' le_rfl (by omega) le_rfl (by omega) le_rfl))
    (Collect_Good_inv hS hS1 Gπ)
  have e : π⁻¹ * (π * σ * π⁻¹ * π) = σ := by group
  rw [e] at G
  obtain ⟨-, ms, v, kc, f, a⟩ := G
  have hNu : ((2 ^ n : ℕ) : ℝ) * (S / 2 ^ n) = S := by
    push_cast
    field_simp
  have hframe : Collect_frame x y S n 0 0 (2 ^ n) = closedRect x y S S := by
    simp only [Collect_frame, Nat.cast_zero, zero_mul, add_zero, hNu]
  refine ⟨ms, v, le_trans kc ?_, fun z hz => f z (by rw [hframe]; exact hz), a⟩
  have hsP : √(T.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
    calc √(T.card : ℝ) ≤ √(((2 ^ n : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast hcard2)
      _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)
  have hD : ((Nat.clog 4 T.card : ℕ) : ℝ) ^ 2 * ((2 ^ Nat.clog 4 T.card : ℕ) : ℝ) ^ 2 ≤
      ((Nat.clog 4 T.card : ℕ) : ℝ) ^ 2 * (4 * √(T.card : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · simp [h0]
    · obtain ⟨-, hD2, -⟩ := Collect_D (by omega : 1 ≤ T.card)
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)
  have hsu : √((T.card : ℝ) * (S / 2 ^ n) ^ 2) = √(T.card : ℝ) * (S / 2 ^ n) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  have key := Collect_cost_final (Ca := Ca) (N := (n : ℝ)) (P := ((2 ^ n : ℕ) : ℝ))
    (u := S / 2 ^ n) hCa.le (by exact_mod_cast hn) (Real.sqrt_nonneg _) hsP
    (by exact_mod_cast Nat.pow_le_pow_left hcn 2) hD
  rw [hNu, ← hsu] at key
  exact key

end TwoThirds
