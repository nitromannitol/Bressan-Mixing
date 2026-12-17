import TwoThirds.Sec4_SlotGeometry

/-!
# Updating the set of finished material

A step changes only the participating slots on the selected rows. The other
cells' slots and the finished material on the complementary rows are disjoint.
-/

noncomputable section

open Set

namespace TwoThirds
open Superexponential (TwoTorus)

private def Sec4_otherHoles (k t : ℕ) (D : Segment) (j : ℕ) (right : ℕ → Set TwoTorus) :
    Set TwoTorus :=
  (⋃ i < 2 * D.n, Sec4_leftRowsFinished k t D i) ∪
    ⋃ (i : ℕ) (_ : i < 2 * D.n) (_ : i ≠ j), right i

private theorem Sec4_segmentHoles_split {k t : ℕ} {D : Segment} {j : ℕ} (hj : j < 2 * D.n)
    (right : ℕ → Set TwoTorus) :
    Sec4_segmentHoles k t D right = right j ∪ Sec4_otherHoles k t D j right := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
    rcases h with h | h
    · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨i, hi, h⟩))
    · by_cases he : i = j
      · exact Or.inl (he ▸ h)
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hi, mem_iUnion.mpr ⟨he, h⟩⟩))
  · intro h
    rcases h with h | (h | h)
    · exact mem_iUnion₂.mpr ⟨j, hj, Or.inr h⟩
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨i, hi, Or.inl h⟩
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
      obtain ⟨_, h⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨i, hi, Or.inr h⟩

private theorem Sec4_otherHoles_disjoint {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n)
    {right : ℕ → Set TwoTorus} (hr : ∀ i < 2 * D.n, right i ⊆ Sec4_coreSlots k t (D, i))
    {A : Set TwoTorus} (hA : A ⊆ Sec4_coreSlots k t (D, j)) (hAr : A ⊆ rowsR (Par.H k t)) :
    Disjoint A (Sec4_otherHoles k t D j right) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases hz' with h | h
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
    exact h.2 (hAr hz)
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
    obtain ⟨he, h⟩ := mem_iUnion.mp h
    have hh := Sec4_coreSlots_disjoint hk hG (Sec4_mem_recutCells.mpr ⟨hD, hj⟩)
      (Sec4_mem_recutCells.mpr ⟨hD, hi⟩) (fun e => he (Prod.mk.inj e).2.symm)
    exact Set.disjoint_left.mp hh (hA hz) (hr i hi h)

theorem Sec4_segmentHoles_switch {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G)
    {j : ℕ} (hj : j < 2 * D.n)
    {right right' : ℕ → Set TwoTorus}
    (hr : ∀ i < 2 * D.n, right i ⊆ Sec4_coreSlots k t (D, i))
    (hR : ∀ i < 2 * D.n, i ≠ j → right' i = right i)
    (hrow : right j ⊆ rowsR (Par.H k t)) :
    Sec4_segmentHoles k t D right' =
      (Sec4_segmentHoles k t D right \ right j) ∪ right' j := by
  have hRest : Sec4_otherHoles k t D j right' = Sec4_otherHoles k t D j right := by
    ext z
    unfold Sec4_otherHoles
    simp only [mem_union, mem_iUnion]
    exact or_congr Iff.rfl (exists_congr fun i => exists_congr fun hi =>
      exists_congr fun hj => by rw [hR i hi hj])
  have hdis := Sec4_otherHoles_disjoint hk hG hD hj hr (hr j hj) hrow
  rw [Sec4_segmentHoles_split hj right', Sec4_segmentHoles_split hj right, hRest]
  ext z
  by_cases h : z ∈ right j
  · have he := fun he => Set.disjoint_left.mp hdis h he
    simp only [mem_union, mem_sdiff, h, not_true_eq_false, and_false, false_or]
    tauto
  · simp [mem_union, mem_sdiff, h, or_comm]

theorem Sec4_segmentHoles_disjoint_new {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G)
    {j : ℕ} (hj : j < 2 * D.n) {right : ℕ → Set TwoTorus}
    (hr : ∀ i < 2 * D.n, right i ⊆ Sec4_coreSlots k t (D, i))
    {B : Set TwoTorus} (hB : B ⊆ Sec4_coreSlots k t (D, j)) (hrow : B ⊆ rowsR (Par.H k t))
    (hdis : Disjoint B (right j)) : Disjoint B (Sec4_segmentHoles k t D right) := by
  rw [Sec4_segmentHoles_split hj]
  exact hdis.union_right (Sec4_otherHoles_disjoint hk hG hD hj hr hB hrow)

theorem Sec4_segmentHoles_modify {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G)
    {j : ℕ} (hj : j < 2 * D.n) {right right' : ℕ → Set TwoTorus} {A B : Set TwoTorus}
    (hr : ∀ i < 2 * D.n, right i ⊆ Sec4_coreSlots k t (D, i))
    (hR : ∀ i < 2 * D.n, i ≠ j → right' i = right i)
    (hA : A ⊆ Sec4_coreSlots k t (D, j)) (hrow : A ⊆ rowsR (Par.H k t))
    (hnew : right' j = (right j \ A) ∪ B) :
    Sec4_segmentHoles k t D right' = (Sec4_segmentHoles k t D right \ A) ∪ B := by
  have hRest : Sec4_otherHoles k t D j right' = Sec4_otherHoles k t D j right := by
    ext z
    unfold Sec4_otherHoles
    simp only [mem_union, mem_iUnion]
    exact or_congr Iff.rfl (exists_congr fun i => exists_congr fun hi =>
      exists_congr fun hn => by rw [hR i hi hn])
  have hdis := Sec4_otherHoles_disjoint hk hG hD hj hr hA hrow
  rw [Sec4_segmentHoles_split hj right', Sec4_segmentHoles_split hj right, hRest, hnew]
  ext z
  by_cases ha : z ∈ A
  · have h' := fun h => Set.disjoint_left.mp hdis ha h
    simp only [mem_union, mem_sdiff, ha, not_true_eq_false, and_false, false_or]
    tauto
  · simp only [mem_union, mem_sdiff, ha, not_false_eq_true, and_true]
    tauto

theorem Sec4_rightSlots_rows (k t : ℕ) (D : Segment) (j : ℕ) :
    Sec4_oldRightSlots k t D j ⊆ rowsR (Par.H k t) ∧
    Sec4_beforeCompressSlots k t D j ⊆ rowsR (Par.H k t) ∧
    Sec4_shiftedRightSlots k t D j ⊆ rowsR (Par.H k t) :=
  ⟨fun _ h => h.elim And.left And.left, fun _ h => h.elim And.left And.left,
    fun _ h => h.elim And.left And.left⟩

theorem Sec4_middleSlots_period (k t : ℕ) (l d : ℝ) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_middleSlots (Par.H k t) l d) :=
  Sec4_VerticalPeriodic.union (Sec4_periodic_slot (l - d) d) (Sec4_periodic_slot l d)

theorem Sec4_displacedSlots_period (k t : ℕ) (l d d' : ℝ) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_displacedSlots (Par.H k t) l d d') :=
  Sec4_VerticalPeriodic.union (Sec4_periodic_slot (Sec4_movedHalfLeft l d d') d)
    (Sec4_periodic_slot (Sec4_movedHalfRight l d d') d)

end TwoThirds
