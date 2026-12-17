import TwoThirds.EdgeStep3Transfer

/-! # Symmetric tile selections for the three correction phases -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

/-- Extend the selection from the left member of each pair to both members.
Only rows of the unit square are used in the permutation. -/
def Edge_pairSelection (C N : ℕ) (left : ℕ → Prop) (pick : ℕ → ℕ → Bool) (i j : ℕ) : Prop :=
  j < N ∧ i ≤ C ∧ (left i ∧ pick i j = true ∨ left (C - i) ∧ pick (C - i) j = true)

theorem Edge_pairSelection_symm {C N : ℕ} {left : ℕ → Prop} {pick : ℕ → ℕ → Bool}
    {i j : ℕ} (h : Edge_pairSelection C N left pick i j) :
    i ≤ C ∧ Edge_pairSelection C N left pick (C - i) j := by
  refine ⟨h.2.1, h.1, Nat.sub_le _ _, ?_⟩
  rw [Nat.sub_sub_self h.2.1]
  exact h.2.2.elim Or.inr Or.inl

theorem Edge_pairSelection_left {C N : ℕ} {left : ℕ → Prop} {pick : ℕ → ℕ → Bool}
    {i j : ℕ} (hj : j < N) (hi : i ≤ C) (hl : left i) (hr : ¬ left (C - i)) :
    Edge_pairSelection C N left pick i j ↔ pick i j = true := by
  simp [Edge_pairSelection, hj, hi, hl, hr]

theorem Edge_pairSelection_right {C N : ℕ} {left : ℕ → Prop} {pick : ℕ → ℕ → Bool}
    {i j : ℕ} (hj : j < N) (hi : i ≤ C) (hl : left i) (hr : ¬ left (C - i)) :
    Edge_pairSelection C N left pick (C - i) j ↔ pick i j = true := by
  simp [Edge_pairSelection, hj, Nat.sub_le, Nat.sub_sub_self hi, hl, hr]

/-- If a sequence repeats at a divisor of the number of rows, its value can
be read at the row reduced modulo the number of rows. -/
theorem Edge_periodic_mod {α : Type*} {M N : ℕ} (hMN : M ∣ N) {f : ℕ → α}
    (hf : ∀ j, f (j + M) = f j) (j : ℕ) :
    f (j % N) = f j := by
  have hmul (a : ℕ) (b : ℕ) : f (a + M * b) = f a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]
  obtain ⟨r, hr⟩ := hMN
  have hEq : j % N + M * (r * (j / N)) = j := by
    rw [← Nat.mul_assoc, ← hr, Nat.mod_add_div]
  calc
    f (j % N) = f (j % N + M * (r * (j / N))) := (hmul _ _).symm
    _ = f j := by rw [hEq]

/-- A grid exchange that is described on the fundamental rows also has the
same description on all their integer translates. -/
theorem Edge_exchange_extend_rows {e : ℝ} {C N i : ℕ} {Y Z : Set TwoTorus} {P : ℕ → ℕ → Prop}
    (hN : (N : ℝ) * (e / 2) = 1) (hNpos : 0 < N)
    (h : ∀ j < N, ∀ᵐ z, z ∈ Edge_tile e i j →
      (z ∈ Z ↔ z + Edge_mOff e C P i j ∈ Y)) (j : ℕ) :
    ∀ᵐ z, z ∈ Edge_tile e i j →
      (z ∈ Z ↔ z + Edge_mOff e C (fun i n => P i (n % N)) i j ∈ Y) := by
  have ht := h (j % N) (Nat.mod_lt _ hNpos)
  rw [← Edge_tile_row_mod hN i j] at ht
  exact ht

/-- A row selected by any phase of the quartet correction has an error on
at least one side before the correction starts. -/
theorem Edge_selected_wrong (b : Edge_rowBits) (upper : ℕ → Bool) (j : ℕ) :
    Edge_before_rows b upper j = true ∨ Edge_middle_rows b upper j = true ∨
      Edge_after_rows b upper j = true → b.1 j = false ∨ b.2 j = true := by
  cases hl : b.1 j <;> cases hr : b.2 j <;> cases hu : upper j <;>
    simp [Edge_before_rows, Edge_middle_rows, Edge_after_rows, hl, hr, hu]

end TwoThirds
