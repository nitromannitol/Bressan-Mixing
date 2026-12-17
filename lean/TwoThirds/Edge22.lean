import TwoThirds.Edge21
import TwoThirds.EdgePeriods

/-! # Lemma 3.1, Step 1: helpers (tex 274-280).

The image under the shift of a column (the shift by `e/2` of tex 274), the periodicity of rectangles
in height, and the bands on which `A_H` or its complement is constant (tex 280: "Each of them lies in
`A_H` or in its complement, since `D_a` divides `H/2`"). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

theorem Edge_shift_image (α β s : ℝ) (Y : Set TwoTorus) (z : TwoTorus) :
    z ∈ (Move.shift α β s).map '' Y ↔
      (z ∈ column α β ∧ up s z ∈ Y) ∨ (z ∉ column α β ∧ z ∈ Y) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases h : y ∈ column α β
    · left
      have e : (Move.shift α β s).map y = down s y := by simp [Move.map, h]
      rw [e, up_down]
      exact ⟨h, hy⟩
    · right
      have e : (Move.shift α β s).map y = y := by simp [Move.map, h]
      rw [e]
      exact ⟨h, hy⟩
  · rintro (⟨h, hy⟩ | ⟨h, hy⟩)
    · have h' : up s z ∈ column α β := h
      exact ⟨up s z, hy, by simp [Move.map, h', down_up]⟩
    · exact ⟨z, hy, by simp [Move.map, h]⟩

/-- A set that is `A_H` or its complement is constant on the bands `(jD, (j + 1)D)` when
`H = 2ND`. -/
theorem Edge_band_const {X : Set TwoTorus} {H D : ℝ} {N : ℕ} (hX : X = stripes H ∨ X = (stripes H)ᶜ)
    (hD : 0 < D) (hN : 0 < N) (hH : H = 2 * N * D) :
    ∃ f : ℕ → ℕ, (∀ j, f j < 2) ∧ ∀ (j : ℕ) (z : TwoTorus), j * D < rep z.2 →
      rep z.2 < j * D + D → (z ∈ X ↔ f j = 1) := by
  rcases hX with rfl | rfl
  · refine ⟨fun j => if j / N % 2 = 0 then 1 else 0, fun j => by dsimp only; split_ifs <;> omega,
      fun j z h1 h2 => ?_⟩
    rw [hH, Edge_stripes_band hD j N hN z h1 h2]
    dsimp only
    split_ifs with h <;> simp [h]
  · refine ⟨fun j => if j / N % 2 = 0 then 0 else 1, fun j => by dsimp only; split_ifs <;> omega,
      fun j z h1 h2 => ?_⟩
    rw [mem_compl_iff, hH, Edge_stripes_band hD j N hN z h1 h2]
    dsimp only
    split_ifs with h <;> simp [h]

end TwoThirds
