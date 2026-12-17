import TwoThirds.EdgeGrid
import TwoThirds.EdgePairColors

/-! # Exhaustion of the same-color pairs after Step 2 -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus)

/-- When the same-color pairs have exactly the area of the finished core,
which consists of same-color pairs, they have zero area outside the core. -/
theorem Edge_sameColor_exhausted {s : ℝ} {Z E core : Set TwoTorus}
    (hcore : MeasurableSet core) (hsub : core ⊆ E)
    (hfull : AgreeOn (Edge_sameColor s Z) univ core)
    (hm : volume (Edge_sameColor s Z ∩ E) ≤ volume core) :
    volume (Edge_sameColor s Z ∩ (E \ core)) = 0 := by
  have hcoreeq : volume (Edge_sameColor s Z ∩ core) = volume core := by
    apply measure_congr
    filter_upwards [Edge_ae_of_agree hfull] with z hz
    apply propext
    simp only [mem_inter_iff, mem_univ, iff_true] at hz ⊢
    exact ⟨And.right, fun h => ⟨hz h, h⟩⟩
  have heq : (Edge_sameColor s Z ∩ E) ∩ core = Edge_sameColor s Z ∩ core := by
    ext z
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
  have hsplit : (Edge_sameColor s Z ∩ E) \ core = Edge_sameColor s Z ∩ (E \ core) := by
    ext z
    simp only [mem_sdiff, mem_inter_iff, and_assoc]
  have hadd := measure_inter_add_sdiff (μ := volume) (Edge_sameColor s Z ∩ E) hcore
  have hmass : volume (Edge_sameColor s Z ∩ E) = volume core := le_antisymm hm (by
    rw [← hcoreeq]
    exact measure_mono (inter_subset_inter_right _ hsub))
  rw [heq, hsplit, hcoreeq, hmass] at hadd
  apply (ENNReal.add_right_inj (measure_ne_top volume core)).1
  simpa only [add_zero] using hadd

theorem Edge_tile_volume_pos {e : ℝ} (he : 0 < e) (i j : ℕ) :
    0 < volume (Edge_tile e i j) := by
  unfold Edge_tile
  refine (isOpen_rect _ _ _ _).measure_pos volume ?_
  exact ⟨pt ((i : ℝ) * (e / 2) + e / 4) ((j : ℝ) * (e / 2) + e / 4),
    pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)⟩

/-- Within an open tile there is at most one bit specifying agreement with
a reference pattern or its complement. -/
theorem Edge_tile_bit_unique {e : ℝ} {X Z : Set TwoTorus} {i j : ℕ}
    (he : 0 < e) {b b' : Bool}
    (h : AgreeOn Z (if b then X else Xᶜ) (Edge_tile e i j))
    (h' : AgreeOn Z (if b' then X else Xᶜ) (Edge_tile e i j)) : b = b' := by
  have noOpp : ¬ AgreeOn X Xᶜ (Edge_tile e i j) := by
    intro hbad
    have hb : X ∆ Xᶜ = univ := by
      ext z
      simp only [mem_symmDiff, mem_compl_iff, not_not, mem_univ, iff_true]
      tauto
    rw [AgreeOn, hb, univ_inter] at hbad
    exact (Edge_tile_volume_pos he i j).ne' hbad
  cases b <;> cases b'
  · rfl
  · exact (noOpp (Edge_agree_trans (Edge_agree_symm (by simpa using h')) (by simpa using h))).elim
  · exact (noOpp (Edge_agree_trans (Edge_agree_symm (by simpa using h)) (by simpa using h'))).elim
  · rfl

/-- The absence of same-color pairs forces the two tiles to carry the same
ordinary bit relative to the complementary striped reference. -/
theorem Edge_tile_bit_periodic {e s : ℝ} {X Z : Set TwoTorus} {M i j : ℕ} {b b' : Bool}
    (he : 0 < e) (hs : (M : ℝ) * (e / 2) = s) (hX : ∀ z, up s z ∈ X ↔ z ∉ X)
    (hbad : volume (Edge_sameColor s Z ∩ Edge_tile e i j) = 0)
    (h : AgreeOn Z (if b then X else Xᶜ) (Edge_tile e i j))
    (h' : AgreeOn Z (if b' then X else Xᶜ) (Edge_tile e i (j + M))) :
    b = b' := by
  have hanti : ∀ᵐ z, z ∈ Edge_tile e i j → (z ∈ Z ↔ up s z ∉ Z) := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hbad
    simp only [mem_setOf_eq, Classical.not_imp] at hz
    refine ⟨?_, hz.1⟩
    change z ∈ Z ↔ up s z ∈ Z
    tauto
  apply Edge_tile_bit_unique he h
  refine Edge_agree_of_ae ?_
  filter_upwards [hanti, Edge_ae_up s (Edge_ae_of_agree h')] with z ha hb hz
  rw [ha hz, hb (Edge_up_tile hs i j hz)]
  cases b' <;> simp [hX]

end TwoThirds
