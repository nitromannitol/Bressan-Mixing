import TwoThirds.EdgeInitialTiles
import TwoThirds.EdgeStep3Tiles

/-! # Periodic ordinary-color bits from exhaustion of the prepared material -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes)

theorem Edge_ordinary_bits {k J t : ℕ} (ht : t < J) {X0 Z E : Set TwoTorus} {part : ℕ → Prop}
    (hX : X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ)
    (hanti : ∀ z, up (Par.H k t / 2) z ∈ X0 ↔ z ∉ X0)
    (hG : Edge_grid_patterns (Par.e k t) (Par.F k J) Z E)
    (hTile : ∀ i j, part i → Edge_tile (Par.e k t) i j ⊆ E)
    (hBad : volume (Edge_sameColor (Par.H k t / 2) Z ∩ E) = 0) :
    ∃ b : ℕ → ℕ → Prop,
      (∀ i j, b i (j + 2 ^ (168 + 8 * k)) ↔ b i j) ∧
      (∀ i j, part i →
        (b i j → AgreeOn Z X0 (Edge_tile (Par.e k t) i j)) ∧
        (¬ b i j → AgreeOn Z X0ᶜ (Edge_tile (Par.e k t) i j))) := by
  classical
  let e := Par.e k t
  let M : ℕ := 2 ^ (168 + 8 * k)
  have he : 0 < e := by
    simp only [e, Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : (M : ℝ) * (e / 2) = Par.H k t / 2 := by
    dsimp [M, e]
    rw [Edge_fine_grid_H]
    ring
  have hF : ∀ z, up (Par.H k t / 2) z ∈ Par.F k J ↔ z ∈ Par.F k J := Edge_F_shift_H k J t ht
  have hlocal (i j : ℕ) (h : part i) :
      volume (Edge_sameColor (Par.H k t / 2) Z ∩ Edge_tile e i j) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (hTile i j h)) hBad
  have hpattern (i j : ℕ) (h : part i) :
      AgreeOn Z univ (Edge_tile e i j) ∨ AgreeOn Z ∅ (Edge_tile e i j) ∨
        AgreeOn Z (Par.F k J) (Edge_tile e i j) := by
    have hh : Edge_intTile e i j ⊆ E := by rw [Edge_intTile_nat]; exact hTile i j h
    simpa only [Edge_intTile_nat] using hG i j hh
  have hbit (i j : ℕ) (hi : part i) : ∃ bit : Bool,
      AgreeOn Z (if bit then X0 else X0ᶜ) (Edge_tile e i j) := by
    apply Edge_solid_tile_bit (Edge_large_stripe_on_tile he hM (Edge_fine_grid_H k t)
      (Edge_fine_grid_scale k t) (by positivity) hX i j)
    rcases hpattern i j hi with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have ex {P : Set TwoTorus} := Edge_exclude_fine_tile (P := P) hs (hlocal i j hi)
        (Edge_F_colors_positive k J t ht i j).1 (Edge_F_colors_positive k J t ht i j).2 hF
      rcases hpattern i (j + M) hi with h' | h' | h'
      · exact (ex (Or.inl rfl) h h').elim
      · exact (ex (Or.inr (Or.inl rfl)) h h').elim
      · exact (ex (Or.inr (Or.inr rfl)) h h').elim
  let bit (i j : ℕ) : Bool := if hi : part i then (hbit i j hi).choose else false
  have hout (i j : ℕ) (hi : part i) :
      AgreeOn Z (if bit i j then X0 else X0ᶜ) (Edge_tile e i j) := by
    simpa only [bit, dif_pos hi] using (hbit i j hi).choose_spec
  refine ⟨fun i j => bit i j = true, fun i j => ?_, fun i j hi => ?_⟩
  · by_cases hi : part i
    · have eq := Edge_tile_bit_periodic he hs hanti (hlocal i j hi) (hout i j hi) (hout i (j + M) hi)
      change bit i (j + M) = true ↔ bit i j = true
      rw [eq]
    · simp [bit, hi]
  · have hh := hout i j hi
    constructor
    · intro h
      simpa [h] using hh
    · intro h
      simpa [h] using hh

end TwoThirds
