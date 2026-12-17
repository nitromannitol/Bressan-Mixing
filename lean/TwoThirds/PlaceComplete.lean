import TwoThirds.PlaceProfile
import TwoThirds.PlaceIteration
import TwoThirds.Sec4_CompressionHoles

/-! ## Endpoint slots and the profile after the last adjacent pair -/

noncomputable section
open Set
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}
  {counts : Segment × ℕ → ℕ}

private theorem Place_empty_slot (a : ℝ) (E : Set TwoTorus) :
    Sec4_openSlot a 0 E = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro z ⟨_,hl,hr⟩
  exact hl.not_ge (by simpa using hr.le)

theorem Place_completed_slots (k t : ℕ) {D : Segment} (hd : D ∈ G) {j : ℕ} (hj : j < 2*D.n) :
    Sec4_compressionSlots k t (Place_pairs G).reverse D j = Sec4_shiftedRightSlots k t D j := by
  classical
  have hp : Sec4_pendingSlots k t (Place_pairs G).reverse D j = ∅ := by
    by_cases h : j = 0
    · subst j
      simp [Sec4_pendingSlots, Sec4_beforeCompressSlots, Sec4_displacedSlots, Place_empty_slot,
        dHalf]
    · have hm : (D,j-1) ∈ (Place_pairs G).reverse :=
        List.mem_reverse.mpr (Place_pairs_mem.mpr ⟨hd,by dsimp; omega⟩)
      simp [Sec4_pendingSlots,hm,show 0 < j by omega]
  rw [Sec4_compressionSlots,hp,empty_union]
  by_cases h : j+1 = 2*D.n
  · have he : Sec4_shiftedRightSlots k t D j = ∅ := by
      simp [Sec4_shiftedRightSlots, Sec4_middleSlots, Place_empty_slot, dHalf, h]
    simp [Sec4_installedSlots,he]
  · have hm : (D,j) ∈ (Place_pairs G).reverse :=
      List.mem_reverse.mpr (Place_pairs_mem.mpr ⟨hd,by dsimp; omega⟩)
    simp [Sec4_installedSlots,hm]

theorem Place_completed_holes (k t : ℕ) {D : Segment} (hd : D ∈ G) :
    Sec4_compressionHoles k t (Place_pairs G).reverse D =
    Sec4_segmentHoles k t D (Sec4_shiftedRightSlots k t D) := by
  unfold Sec4_compressionHoles Sec4_segmentHoles
  apply iUnion_congr
  intro j
  apply iUnion_congr
  intro hj
  rw [Place_completed_slots k t hd hj]

theorem Place_completed (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (h : Sec4_SegmentProfile k J t G flip
      (Sec4_compressionHoles k t (Place_pairs G).reverse) counts X) :
    Sec4_RightReserveState k J t G flip counts [] X := by
  apply Place_profile hk hG
  refine ⟨h.gaps,?_,h.left,h.right⟩
  intro D hd
  have hh := h.profile D hd
  rwa [Place_completed_holes k t hd] at hh

end TwoThirds
