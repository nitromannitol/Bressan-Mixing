import TwoThirds.EdgeStep3Rows
import TwoThirds.EdgeGrid

/-! # Transfer of the Step 3 schedule from bits to sets -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus stripes)

theorem Edge_tile_row_mod {e : ℝ} {N : ℕ} (hN : (N : ℝ) * (e / 2) = 1) (i j : ℕ) :
    Edge_tile e i j = Edge_tile e i (j % N) := by
  have hsum : (j / N : ℕ) * N + j % N = j := Nat.div_add_mod' j N
  have hsumR : (j : ℝ) = ((j / N : ℕ) : ℝ) * N + ((j % N : ℕ) : ℝ) := by
    exact_mod_cast hsum.symm
  have hy : j * (e / 2) = (j % N : ℕ) * (e / 2) + ((j / N : ℕ) : ℝ) := by
    calc
      (j : ℝ) * (e / 2) =
          ((j % N : ℕ) : ℝ) * (e / 2) + ((j / N : ℕ) : ℝ) * ((N : ℝ) * (e / 2)) := by
        rw [hsumR]
        ring
      _ = _ := by rw [hN, mul_one]
  unfold Edge_tile
  rw [hy, Edge_rect_add_nat]

/-- The two paired columns of the correction schedule, in terms of their
agreement with the two ordinary colors on each grid tile. -/
def Edge_pairAgreement (e : ℝ) (i i' : ℕ) (X0 Y : Set TwoTorus) (bits : Edge_rowBits) : Prop :=
  (∀ j, AgreeOn Y (if bits.1 j then X0 else X0ᶜ) (Edge_tile e i j)) ∧
    (∀ j, AgreeOn Y (if bits.2 j then X0 else X0ᶜ) (Edge_tile e i' j))

/-- A shift by one half-period reverses the reference bit of the translated tile. -/
theorem Edge_shift_color {X0 X Z : Set TwoTorus} {e s : ℝ} {M i j : ℕ} (bit : Bool)
    (hs : (M : ℝ) * (e / 2) = s) (hX0 : ∀ z, up s z ∈ X0 ↔ z ∉ X0)
    (hZ : AgreeOn Z {z | up s z ∈ X} (Edge_tile e i j))
    (hX : AgreeOn X (if bit then X0 else X0ᶜ) (Edge_tile e i (j + M))) :
    AgreeOn Z (if !bit then X0 else X0ᶜ) (Edge_tile e i j) := by
  refine Edge_agree_of_ae ?_
  filter_upwards [Edge_ae_of_agree hZ, Edge_ae_up s (Edge_ae_of_agree hX)] with z h₁ h₂ hz
  rw [h₁ hz, h₂ (Edge_up_tile hs i j hz)]
  cases bit <;> simp [hX0]

theorem Edge_pair_finish_agreement {X0 X Z : Set TwoTorus} {e s : ℝ} {M i i' : ℕ}
    {bits : Edge_rowBits}
    (hs : (M : ℝ) * (e / 2) = s) (hX0 : ∀ z, up s z ∈ X0 ↔ z ∉ X0)
    (hl : ∀ j, AgreeOn Z X (Edge_tile e i j))
    (hr : ∀ j, AgreeOn Z {z | up s z ∈ X} (Edge_tile e i' j))
    (h : Edge_pairAgreement e i i' X0 X bits) :
    Edge_pairAgreement e i i' X0 Z (Edge_finish_bits M bits) :=
  ⟨fun j => Edge_agree_trans (hl j) (h.1 j),
    fun j => Edge_shift_color (bits.2 (j + M)) hs hX0 (hr j) (h.2 (j + M))⟩

/-- The two horizontal translations of a selected pair carry the bits in
opposite directions. Other rows are left unchanged. -/
theorem Edge_pair_exchange_agreement {e H : ℝ} {C i : ℕ} {X0 X Z : Set TwoTorus}
    {bits : Edge_rowBits} {P : ℕ → ℕ → Prop} {selected : ℕ → Bool}
    (hi : i ≤ C) (hX0 : X0 = stripes H ∨ X0 = (stripes H)ᶜ)
    (hsel : ∀ j, P i j ↔ selected j = true)
    (hsel' : ∀ j, P (C - i) j ↔ selected j = true)
    (hl : ∀ j, ∀ᵐ z, z ∈ Edge_tile e i j → (z ∈ Z ↔ z + Edge_mOff e C P i j ∈ X))
    (hr : ∀ j, ∀ᵐ z, z ∈ Edge_tile e (C - i) j →
      (z ∈ Z ↔ z + Edge_mOff e C P (C - i) j ∈ X))
    (h : Edge_pairAgreement e i (C - i) X0 X bits) :
    Edge_pairAgreement e i (C - i) X0 Z (Edge_exchange_bits selected bits) := by
  constructor
  · intro j
    have key := Edge_exchange_color hX0 (fun _ => hi) (bits.1 j) (bits.2 j) (hl j) (h.1 j) (h.2 j)
    cases hselect : selected j
    · have hp : ¬ P i j := by simp [hsel, hselect]
      simpa [Edge_exchange_bits, hselect, hp] using key
    · have hp : P i j := (hsel j).2 hselect
      simpa [Edge_exchange_bits, hselect, hp] using key
  · intro j
    have hmirror : C - (C - i) = i := Nat.sub_sub_self hi
    have hsource : AgreeOn X (if bits.1 j then X0 else X0ᶜ) (Edge_tile e (C - (C - i)) j) := by
      rw [hmirror]
      exact h.1 j
    have key := Edge_exchange_color hX0 (fun _ => Nat.sub_le _ _) (bits.2 j) (bits.1 j)
      (hr j) (h.2 j) hsource
    cases hselect : selected j
    · have hp : ¬ P (C - i) j := by simp [hsel', hselect]
      simpa [Edge_exchange_bits, hselect, hp] using key
    · have hp : P (C - i) j := (hsel' j).2 hselect
      simpa [Edge_exchange_bits, hselect, hp] using key

/-- Set-level effect of one selected horizontal exchange phase on a paired
column, with the selection exposed on each side. -/
def Edge_pairSwapRel (e : ℝ) (C i : ℕ) (X Z : Set TwoTorus)
    (P : ℕ → ℕ → Prop) (selected : ℕ → Bool) : Prop :=
  (∀ j, P i j ↔ selected j = true) ∧
    (∀ j, P (C - i) j ↔ selected j = true) ∧
    (∀ j, ∀ᵐ z, z ∈ Edge_tile e i j → (z ∈ Z ↔ z + Edge_mOff e C P i j ∈ X)) ∧
    (∀ j, ∀ᵐ z, z ∈ Edge_tile e (C - i) j → (z ∈ Z ↔ z + Edge_mOff e C P (C - i) j ∈ X))

/-- Exterior effect of one arm finish on a paired column. -/
def Edge_pairFinishRel (e s : ℝ) (i i' : ℕ) (X Z : Set TwoTorus) : Prop :=
  (∀ j, AgreeOn Z X (Edge_tile e i j)) ∧
    (∀ j, AgreeOn Z {z | up s z ∈ X} (Edge_tile e i' j))

/-- The three exchange phases and two finishes restore the required set on the
paired columns. The intermediate sets may depend on the recursive callback. -/
theorem Edge_correct_pair {e H : ℝ} {C i M : ℕ} {X0 Z0 Z1 Z2 Z3 Z4 Z5 : Set TwoTorus}
    {Pbefore Pmiddle Pafter : ℕ → ℕ → Prop}
    (hi : i ≤ C) (hs : (M : ℝ) * (e / 2) = H / 2)
    (hX0 : X0 = stripes H ∨ X0 = (stripes H)ᶜ) (hH : ∀ z, up (H / 2) z ∈ X0 ↔ z ∉ X0)
    {bits : Edge_rowBits} (hl : ∀ j, bits.1 (j + M) = bits.1 j)
    (hr : ∀ j, bits.2 (j + M) = bits.2 j)
    (h0 : Edge_pairAgreement e i (C - i) X0 Z0 bits) (hM : 0 < M)
    (hbefore : Edge_pairSwapRel e C i Z0 Z1 Pbefore (Edge_before_rows bits (Edge_upper_row M)))
    (hfinish₁ : Edge_pairFinishRel e (H / 2) i (C - i) Z1 Z2)
    (hmiddle : Edge_pairSwapRel e C i Z2 Z3 Pmiddle (Edge_middle_rows bits (Edge_upper_row M)))
    (hfinish₂ : Edge_pairFinishRel e (H / 2) i (C - i) Z3 Z4)
    (hafter : Edge_pairSwapRel e C i Z4 Z5 Pafter (Edge_after_rows bits (Edge_upper_row M))) :
    (∀ j, AgreeOn Z5 X0 (Edge_tile e i j)) ∧
      (∀ j, AgreeOn Z5 X0ᶜ (Edge_tile e (C - i) j)) := by
  obtain ⟨s₁, s₂, t₁, t₂⟩ := hbefore
  have h1 := Edge_pair_exchange_agreement hi hX0 s₁ s₂ t₁ t₂ h0
  have h2 := Edge_pair_finish_agreement hs hH hfinish₁.1 hfinish₁.2 h1
  obtain ⟨s₁, s₂, t₁, t₂⟩ := hmiddle
  have h3 := Edge_pair_exchange_agreement hi hX0 s₁ s₂ t₁ t₂ h2
  have h4 := Edge_pair_finish_agreement hs hH hfinish₂.1 hfinish₂.2 h3
  obtain ⟨s₁, s₂, t₁, t₂⟩ := hafter
  have h5 := Edge_pair_exchange_agreement hi hX0 s₁ s₂ t₁ t₂ h4
  rw [Edge_correct_rows M bits (Edge_upper_row M) hl hr (Edge_upper_row_add hM)] at h5
  exact ⟨fun j => by simpa using h5.1 j, fun j => by simpa using h5.2 j⟩

end TwoThirds
