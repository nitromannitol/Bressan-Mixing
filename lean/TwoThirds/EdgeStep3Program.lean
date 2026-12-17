import TwoThirds.EdgeStep3Columns
import TwoThirds.EdgeStep4Cost

/-! # The three correction exchanges around the two arm finishes -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

def Edge_pairBits (C : ℕ) (bits : ℕ → ℕ → Bool) (i : ℕ) : Edge_rowBits :=
  (bits i, bits (C - i))

/-- The finite exchange plan determined by the color bits and the square
windows. The only selected pairs have an incorrect initial bit on one side. -/
theorem Edge_correction_exchanges (h22a : lemma_2_2_a_statement) :
    ∃ C₀ > (0 : ℝ), ∀ (e : ℝ) (N M C : ℕ), 0 < e → (N : ℝ) * (e / 2) = 1 →
    0 < M → 2 * M ∣ N →
    ∀ (left : ℕ → Prop) (bits : ℕ → ℕ → Bool) (Q : List (ℕ × ℕ × ℕ)),
      (∀ i, left i → i ≤ C ∧ i < N ∧ C - i < N ∧ ¬ left (C - i)) →
      (∀ i j, bits i (j + M) = bits i j) →
      (∀ q ∈ Q, 1 ≤ q.2.2 ∧ q.1 + 2 ^ q.2.2 ≤ N ∧ q.2.1 + 2 ^ q.2.2 ≤ N) →
      (∀ i j, left i → j < N → (bits i j = false ∨ bits (C - i) j = true) →
        ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 (C - i) j) →
      ∃ (before middle after : List Move),
        (∀ μ ∈ before ++ middle ++ after, μ.IsHalf ∧ μ.Valid) ∧
        totalCost (before ++ middle ++ after) ≤
          3 * (Q.map fun q => C₀ * (q.2.2 : ℝ) ^ 2 * ((2 : ℝ) ^ q.2.2 * (e / 2)) ^ 2).sum ∧
        (∀ ms ∈ [before, middle, after], ∀ z,
          (∀ q ∈ Q, z ∉ column (q.1 * (e / 2)) (q.1 * (e / 2) + 2 ^ q.2.2 * (e / 2))) →
          compose ms z = z) ∧
        (∀ ms ∈ [before, middle, after], ∀ Y i j, i < N → j < N →
          ¬ left i → ¬ left (C - i) → AgreeOn (compose ms '' Y) Y (Edge_tile e i j)) ∧
        ∀ (H : ℝ) (X0 Z0 Z2 Z4 : Set TwoTorus), (M : ℝ) * (e / 2) = H / 2 →
        (X0 = stripes H ∨ X0 = (stripes H)ᶜ) → (∀ z, up (H / 2) z ∈ X0 ↔ z ∉ X0) →
        ∀ i, left i → Edge_pairAgreement e i (C - i) X0 Z0 (Edge_pairBits C bits i) →
          Edge_pairFinishRel e (H / 2) i (C - i) (compose before '' Z0) Z2 →
          Edge_pairFinishRel e (H / 2) i (C - i) (compose middle '' Z2) Z4 →
          (∀ j, AgreeOn (compose after '' Z4) X0 (Edge_tile e i j)) ∧
          (∀ j, AgreeOn (compose after '' Z4) X0ᶜ (Edge_tile e (C - i) j)) := by
  obtain ⟨C₀, hC₀, hex⟩ := Edge_ex_list h22a
  refine ⟨C₀, hC₀, fun e N M C he hN hM hMN left bits Q hl hb hQ hcov => ?_⟩
  let pick₁ (i j : ℕ) := Edge_before_rows (Edge_pairBits C bits i) (Edge_upper_row M) j
  let pick₂ (i j : ℕ) := Edge_middle_rows (Edge_pairBits C bits i) (Edge_upper_row M) j
  let pick₃ (i j : ℕ) := Edge_after_rows (Edge_pairBits C bits i) (Edge_upper_row M) j
  let P₁ := Edge_pairSelection C N left pick₁
  let P₂ := Edge_pairSelection C N left pick₂
  let P₃ := Edge_pairSelection C N left pick₃
  have hcover (pick : ℕ → ℕ → Bool)
      (hwrong : ∀ i j, pick i j = true → bits i j = false ∨ bits (C - i) j = true) :
      ∀ i j, Edge_pairSelection C N left pick i j →
        ∃ q ∈ Q, Edge_inSq q.1 q.2.1 q.2.2 i j ∧ Edge_inSq q.1 q.2.1 q.2.2 (C - i) j := by
    rintro i j ⟨hj, hi, ⟨hil, hsel⟩ | ⟨hil, hsel⟩⟩
    · exact hcov i j hil hj (hwrong i j hsel)
    · obtain ⟨q, hq, hR, hL⟩ := hcov (C - i) j hil hj (hwrong (C - i) j hsel)
      rw [Nat.sub_sub_self hi] at hL
      exact ⟨q, hq, hL, hR⟩
  have hw₁ i j (h : pick₁ i j = true) :=
    Edge_selected_wrong (Edge_pairBits C bits i) (Edge_upper_row M) j (Or.inl h)
  have hw₂ i j (h : pick₂ i j = true) :=
    Edge_selected_wrong (Edge_pairBits C bits i) (Edge_upper_row M) j (Or.inr (Or.inl h))
  have hw₃ i j (h : pick₃ i j = true) :=
    Edge_selected_wrong (Edge_pairBits C bits i) (Edge_upper_row M) j (Or.inr (Or.inr h))
  obtain ⟨before, hv₁, hc₁, hf₁, h₁⟩ := hex e C N he hN Q P₁ hQ
    (fun _ _ => Edge_pairSelection_symm) (hcover pick₁ hw₁)
  obtain ⟨middle, hv₂, hc₂, hf₂, h₂⟩ := hex e C N he hN Q P₂ hQ
    (fun _ _ => Edge_pairSelection_symm) (hcover pick₂ hw₂)
  obtain ⟨after, hv₃, hc₃, hf₃, h₃⟩ := hex e C N he hN Q P₃ hQ
    (fun _ _ => Edge_pairSelection_symm) (hcover pick₃ hw₃)
  refine ⟨before, middle, after, ?_, ?_, ?_, ?_, fun H X0 Z0 Z2 Z4 hMH hX0 hH i hi hinit hF₁ hF₂ => ?_⟩
  · intro μ hμ
    simp only [List.mem_append] at hμ
    rcases hμ with (h | h) | h
    exacts [hv₁ μ h, hv₂ μ h, hv₃ μ h]
  · rw [totalCost_append, totalCost_append]
    linarith
  · intro ms hms z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl
    exacts [hf₁ z hz, hf₂ z hz, hf₃ z hz]
  · have keep (pick : ℕ → ℕ → Bool) (ms : List Move)
        (hms : ∀ Y : Set TwoTorus, ∀ᵐ z, ∀ i j, i < N → j < N → z ∈ Edge_tile e i j →
          (z ∈ compose ms '' Y ↔ z + Edge_mOff e C (Edge_pairSelection C N left pick) i j ∈ Y)) :
        ∀ (Y : Set TwoTorus) i j, i < N → j < N → ¬ left i → ¬ left (C - i) →
          AgreeOn (compose ms '' Y) Y (Edge_tile e i j) := by
      intro Y i j hi hj hl₁ hl₂
      have hsel : ¬ Edge_pairSelection C N left pick i j := fun h =>
        h.2.2.elim (fun h => hl₁ h.1) (fun h => hl₂ h.1)
      refine Edge_agree_of_ae ?_
      filter_upwards [hms Y] with z hz hT
      simpa only [Edge_mOff_neg hsel, add_zero] using hz i j hi hj hT
    intro ms hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
    rcases hms with rfl | rfl | rfl
    exacts [keep pick₁ _ h₁, keep pick₂ _ h₂, keep pick₃ _ h₃]
  have hNpos : 0 < N := by
    by_contra h
    have e0 : N = 0 := by omega
    simp [e0] at hN
  have hMb : M ∣ N := (dvd_mul_left M 2).trans hMN
  have hphase : ∀ j, Edge_upper_row M (j + 2 * M) = Edge_upper_row M j := by
    intro j
    rw [show j + 2 * M = (j + M) + M by omega, Edge_upper_row_add hM, Edge_upper_row_add hM]
    simp
  have hbits (i j : ℕ) : bits i (j % N) = bits i j := Edge_periodic_mod hMb (hb i) j
  have hupper (j : ℕ) : Edge_upper_row M (j % N) = Edge_upper_row M j :=
    Edge_periodic_mod hMN hphase j
  obtain ⟨hiC, hiN, hmN, hnot⟩ := hl i hi
  have lift (pick : ℕ → ℕ → Bool) (hper : ∀ j, pick i (j % N) = pick i j)
      (ms : List Move) (Z : Set TwoTorus)
      (hms : ∀ᵐ z, ∀ i j, i < N → j < N → z ∈ Edge_tile e i j →
        (z ∈ compose ms '' Z ↔ z + Edge_mOff e C (Edge_pairSelection C N left pick) i j ∈ Z)) :
      Edge_pairSwapRel e C i Z (compose ms '' Z)
        (fun i j => Edge_pairSelection C N left pick i (j % N)) (pick i) := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · change Edge_pairSelection C N left pick i (j % N) ↔ pick i j = true
      rw [Edge_pairSelection_left (Nat.mod_lt _ hNpos) hiC hi hnot, hper]
    · change Edge_pairSelection C N left pick (C - i) (j % N) ↔ pick i j = true
      rw [Edge_pairSelection_right (Nat.mod_lt _ hNpos) hiC hi hnot, hper]
    · exact Edge_exchange_extend_rows hN hNpos (fun j hj => hms.mono fun z hz => hz i j hiN hj) j
    · exact Edge_exchange_extend_rows hN hNpos (fun j hj => hms.mono fun z hz => hz (C - i) j hmN hj) j
  have hp₁ (j : ℕ) : pick₁ i (j % N) = pick₁ i j := by
    simp [pick₁, Edge_before_rows, Edge_pairBits, hbits, hupper]
  have hp₂ (j : ℕ) : pick₂ i (j % N) = pick₂ i j := by
    simp [pick₂, Edge_middle_rows, Edge_pairBits, hbits, hupper]
  have hp₃ (j : ℕ) : pick₃ i (j % N) = pick₃ i j := by
    simp [pick₃, Edge_after_rows, Edge_before_rows, Edge_pairBits, hbits, hupper]
  exact Edge_correct_pair hiC hMH hX0 hH (hb i) (hb (C - i)) hinit hM
    (lift pick₁ hp₁ before Z0 (h₁ Z0)) hF₁ (lift pick₂ hp₂ middle Z2 (h₂ Z2)) hF₂
    (lift pick₃ hp₃ after Z4 (h₃ Z4))

end TwoThirds
