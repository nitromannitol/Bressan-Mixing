import TwoThirds.PlaceZone
import TwoThirds.Sec4_CompressionHoles
import TwoThirds.Sec4_CompressionModel
import TwoThirds.Sec4_ProfileExchange

/-!
# Apply the compression program to the actual segment colors

The world outside the two occupied reserves follows the compression map
modulo `H`. The two updated cursors carry the prepared and finished colors
recorded by the executable compression theorem.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

private theorem Sec4_openSlot_zero (a : ℝ) (E : Set TwoTorus) :
    Sec4_openSlot a 0 E = ∅ := by
  ext z
  constructor
  · rintro ⟨_, h₀, h₁⟩
    exact False.elim (by linarith only [h₀, h₁])
  · simp

theorem Sec4_placeUpdates (hExecute : PlaceExecute) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
      {R : ℕ → Input → Set TwoTorus → List Move},
      k₀ ≤ k → t < J → Sec4_GroupInput k t G →
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
      ∀ flip, PlacePairStep k t G R C
        (fun done => Sec4_SegmentProfile k J t G flip (Sec4_compressionHoles k t done)) := by
  obtain ⟨C, hC, k₀, hexecute⟩ := hExecute
  refine ⟨C, hC, max 5 k₀, ?_⟩
  intro k J t G R hk ht hG hR flip p done n X hp _ hpnew hn₀ hn₁ hn hX
  have hk' : 5 ≤ k := by omega
  obtain ⟨D, j⟩ := p
  obtain ⟨hD, hj⟩ := Place_pairs_mem.mp hp
  change D ∈ G at hD
  change j + 1 < 2 * D.n at hj
  let p : Segment × ℕ := (D, j)
  let q : Segment × ℕ := Place_next p
  have hpC : p ∈ Sec4_recutCells G := Sec4_mem_recutCells.mpr ⟨hD, show j < 2 * D.n by omega⟩
  have hqC : q ∈ Sec4_recutCells G := Sec4_mem_recutCells.mpr ⟨hD, hj⟩
  let d := dHalf (Par.w k t) D.n D.b (j + 1)
  have hsmall := Sec4_group_halfWidths hG hD
  have hd : IsHalfWidth k t d := Sec4_dHalf_bounds hsmall hj.le
  obtain ⟨hA, hB, hupdate⟩ := Sec4_compressionHoles_step hk' hG hD hj hpnew
  by_cases hzero : d = 0
  · have heA : Sec4_beforeCompressSlots k t D (j + 1) = ∅ := by
      change Sec4_displacedSlots (Par.H k t) (Sec4_recutCenter k t D (j + 1)) d _ = ∅
      simp only [hzero, Sec4_displacedSlots, Sec4_openSlot_zero, union_empty]
    have heB : Sec4_shiftedRightSlots k t D j = ∅ := by
      change Sec4_middleSlots (Par.H k t) (Sec4_recutCenter k t D j) d = ∅
      simp only [hzero, Sec4_middleSlots, Sec4_openSlot_zero, union_empty]
    change Sec4_compressionHoles k t (p :: done) D =
      (Sec4_compressionHoles k t done D \ Sec4_beforeCompressSlots k t D (j + 1)) ∪
        Sec4_shiftedRightSlots k t D j at hupdate
    rw [heA, heB, sdiff_empty, union_empty] at hupdate
    have hdist : 0 ≤ Place_pairCost k t p := by
      have h₀ := (Sec4_dHalf_bounds hsmall (by omega : j ≤ 2 * D.n)).2.1
      have h₁ := (Sec4_dHalf_bounds hsmall (by omega : j + 2 ≤ 2 * D.n)).2.1
      dsimp [Place_pairCost, Sec4_reserveDistance, p, d] at hd ⊢
      linarith [hd.2.1, h₀, h₁, Sec4_g_pos k t]
    refine ⟨0, 0, n, [], Nat.zero_le _, Nat.zero_le _, by simp [Place_increase],
      ⟨by simp, by simp, ?_, by simp [runR], ?_⟩, ?_⟩
    · simpa only [List.map_nil, List.sum_nil] using mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) hdist
    · simp [runR, Sec4_Exterior, compose_nil, down]
    · rw [show compose (runR R [] X) '' X = X from Set.image_id X]
      refine ⟨hX.gaps, ?_, hX.left, hX.right⟩
      intro T hT
      by_cases h : T = D
      · subst T; rw [hupdate]; exact hX.profile D hT
      · rw [Sec4_compressionHoles_other k t done p h]
        exact hX.profile T hT
  obtain ⟨i, j', m, ss, hi, hj', hinc, hs, hpa, hqa, hmodel⟩ :=
    hexecute (by omega : k₀ ≤ k) ht hG hp (lt_of_le_of_ne hd.2.1 (Ne.symm hzero)) hn₀ hn₁
      (hX.right p hpC) (hX.right q hqC) hR
  refine ⟨i, j', m, ss, hi, hj', hinc, hs, ?_⟩
  obtain ⟨hex, hcolor, hsnd⟩ := Sec4_compressionModel hk' hG hD hj flip
  have hSlotsR := (Sec4_allSlots_inside hk' hG hqC).2.1
  have hSlotsL := (Sec4_allSlots_inside hk' hG hpC).2.2
  refine Sec4_profileExchange (D := D) (E := PlaceZone k t p) (by omega) hX hex hA hB
    (hSlotsR.trans (Sec4_coreSlots_in_segment hk' hG hqC))
    (hSlotsL.trans (Sec4_coreSlots_in_segment hk' hG hpC)) hcolor hsnd hupdate
    (fun _ _ h => Sec4_compressionHoles_other k t done p h)
    (fun T _ => Sec4_compressionHoles_periodic k t _ T) ?_ ?_
    (fun _ h => Place_zone_gap hk' hG hp h)
    ((measurableSet_column _ _).union (measurableSet_column _ _)) ?_
    (fun _ h => Place_zone_left hk' hG hp h) hs.valid hmodel (fun s _ => hn s) ?_
  · intro T hT hne
    rw [Set.disjoint_union_right]
    exact ⟨(Sec4_coreSlots_avoid_other_segment hk' hG hqC hT hne).mono_right hSlotsR,
      (Sec4_coreSlots_avoid_other_segment hk' hG hpC hT hne).mono_right hSlotsL⟩
  · intro gap hgap
    rw [Set.disjoint_union_right]
    exact ⟨(Sec4_coreSlots_avoid_gap hk' hG hqC hgap).mono_right hSlotsR,
      (Sec4_coreSlots_avoid_gap hk' hG hpC hgap).mono_right hSlotsL⟩
  · rintro z (h | h)
    · exact mem_iUnion₂.mpr ⟨p, hpC, Or.inr h⟩
    · exact mem_iUnion₂.mpr ⟨q, hqC, Or.inr h⟩
  · intro s hs
    by_cases hp' : s = p
    · rw [hp']
      exact Or.inr hpa
    by_cases hq' : s = q
    · rw [hq']
      exact Or.inr hqa
    exact Or.inl ⟨Place_zone_right hk' hG hp hs hp' hq', hinc.2.2 s hp' hq'⟩

end TwoThirds
