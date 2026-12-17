import TwoThirds.EdgeStep3Ex

/-! # The Step 3 correction on all grid rows -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

/-- The color bits of the two columns that are paired across the arms. -/
abbrev Edge_rowBits := (ℕ → Bool) × (ℕ → Bool)

/-- Exchange the two tiles on each selected row. -/
def Edge_exchange_bits (selected : ℕ → Bool) (bits : Edge_rowBits) : Edge_rowBits :=
  (fun j => if selected j then bits.2 j else bits.1 j,
   fun j => if selected j then bits.1 j else bits.2 j)

/-- An arm finish fixes the left tiles and moves the right tiles down by `M`
rows. The shift exchanges the two reference colors on the right side. -/
def Edge_finish_bits (M : ℕ) (bits : Edge_rowBits) : Edge_rowBits :=
  (bits.1, fun j => !bits.2 (j + M))

def Edge_before_rows (bits : Edge_rowBits) (upper : ℕ → Bool) (j : ℕ) : Bool :=
  if upper j then !bits.1 j && !bits.2 j else bits.1 j && bits.2 j

def Edge_middle_rows (bits : Edge_rowBits) (upper : ℕ → Bool) (j : ℕ) : Bool :=
  if upper j then !bits.1 j && bits.2 j else !bits.1 j || bits.2 j

def Edge_after_rows (bits : Edge_rowBits) (upper : ℕ → Bool) (j : ℕ) : Bool :=
  Edge_before_rows bits upper j || (!bits.1 j && bits.2 j)

/-- The three selections depend only on the initial bits and the row's position
in its pair. The construction corrects both columns at every height. -/
theorem Edge_correct_rows (M : ℕ) (bits : Edge_rowBits) (upper : ℕ → Bool)
    (hl : ∀ j, bits.1 (j + M) = bits.1 j) (hr : ∀ j, bits.2 (j + M) = bits.2 j)
    (hu : ∀ j, upper (j + M) = !upper j) :
    Edge_exchange_bits (Edge_after_rows bits upper)
      (Edge_finish_bits M (Edge_exchange_bits (Edge_middle_rows bits upper)
        (Edge_finish_bits M (Edge_exchange_bits (Edge_before_rows bits upper) bits)))) =
      (fun _ => true, fun _ => false) := by
  apply Prod.ext <;> funext j
  all_goals
    cases hleft : bits.1 j <;> cases hright : bits.2 j <;> cases hupper : upper j <;>
      simp [Edge_exchange_bits, Edge_finish_bits, Edge_before_rows, Edge_middle_rows, Edge_after_rows,
        hl, hr, hu, hleft, hright, hupper]

/-- One row from each pair lies in the upper half of its period. -/
def Edge_upper_row (M j : ℕ) : Bool := decide ((j / M) % 2 = 1)

theorem Edge_upper_row_add {M : ℕ} (hM : 0 < M) (j : ℕ) :
    Edge_upper_row M (j + M) = !Edge_upper_row M j := by
  unfold Edge_upper_row
  rw [Nat.add_div_of_dvd_left (dvd_refl M), Nat.div_self hM]
  by_cases h : (j / M) % 2 = 1
  · have h' : ¬ (j / M + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (j / M + 1) % 2 = 1 := by omega
    simp [h, h']

/-- On each destination tile, an exchange transfers the bit from the same
height of its source column. The unselected tiles retain their original bits. -/
theorem Edge_exchange_color {e H : ℝ} {X Y Z : Set TwoTorus} {C i j : ℕ}
    {P : ℕ → ℕ → Prop} (hX : X = Superexponential.stripes H ∨ X = (Superexponential.stripes H)ᶜ)
    (hi : P i j → i ≤ C) (b b' : Bool)
    (hlocal : ∀ᵐ z, z ∈ Edge_tile e i j → (z ∈ Z ↔ z + Edge_mOff e C P i j ∈ Y))
    (hY : AgreeOn Y (if b then X else Xᶜ) (Edge_tile e i j))
    (hY' : AgreeOn Y (if b' then X else Xᶜ) (Edge_tile e (C - i) j)) :
    AgreeOn Z (if P i j then (if b' then X else Xᶜ) else (if b then X else Xᶜ))
      (Edge_tile e i j) := by
  classical
  by_cases hP : P i j
  · rw [if_pos hP]
    have hoff := Edge_mOff_pos (e := e) (Cg := C) hP
    refine Edge_agree_of_ae ?_
    filter_upwards [hlocal, Edge_ae_add (Edge_mOff e C P i j) (Edge_ae_of_agree hY')]
      with z hz hmem htile
    have ht := Edge_tile_mirror_mem (hi hP) htile
    rw [hoff] at hmem
    rw [hz htile, hoff, hmem ht]
    rcases hX with rfl | rfl <;> cases b' <;>
      simp [Edge_stripes_addx]
  · rw [if_neg hP]
    exact Edge_agree_trans (Edge_agree_of_ae (hlocal.mono fun z hz htile => by
      simpa only [Edge_mOff_neg hP, add_zero] using hz htile)) hY

end TwoThirds
