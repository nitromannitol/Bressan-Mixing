import TwoThirds.Sec4_HoleUpdate

/-!
# The positions after any set of consecutive-center exchanges

A cell's displaced slots are removed when the exchange at its left neighbor
runs. Its centered slots are installed when the exchange with its right
neighbor runs.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

def Sec4_pendingSlots (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) (j : ℕ) :
    Set TwoTorus := by
  classical
  exact if 0 < j ∧ (D, j - 1) ∈ done then ∅ else Sec4_beforeCompressSlots k t D j

def Sec4_installedSlots (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) (j : ℕ) :
    Set TwoTorus := by
  classical
  exact if (D, j) ∈ done then Sec4_shiftedRightSlots k t D j else ∅

def Sec4_compressionSlots (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) (j : ℕ) :
    Set TwoTorus :=
  Sec4_pendingSlots k t done D j ∪ Sec4_installedSlots k t done D j

def Sec4_compressionHoles (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) :
    Set TwoTorus :=
  Sec4_segmentHoles k t D (Sec4_compressionSlots k t done D)

theorem Sec4_compressionSlots_init (k t : ℕ) (D : Segment) :
    Sec4_compressionSlots k t [] D = Sec4_beforeCompressSlots k t D := by
  funext j
  simp [Sec4_compressionSlots, Sec4_pendingSlots, Sec4_installedSlots]

theorem Sec4_compressionSlots_inside {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) (done : List (Segment × ℕ)) {i : ℕ} (hi : i < 2 * D.n) :
    Sec4_compressionSlots k t done D i ⊆ Sec4_coreSlots k t (D, i) := by
  classical
  have hs := Sec4_allSlots_inside hk hG (p := (D, i)) (Sec4_mem_recutCells.mpr ⟨hD, hi⟩)
  unfold Sec4_compressionSlots Sec4_pendingSlots Sec4_installedSlots
  split_ifs <;> exact union_subset (by first | exact empty_subset _ | exact hs.2.1)
    (by first | exact empty_subset _ | exact hs.2.2)

theorem Sec4_compressionHoles_periodic (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_compressionHoles k t done D) := by
  apply Sec4_periodic_segmentHoles
  intro j
  unfold Sec4_compressionSlots Sec4_pendingSlots Sec4_installedSlots
  split_ifs <;> apply Sec4_VerticalPeriodic.union <;>
    first | exact fun _ _ => Iff.rfl | exact Sec4_displacedSlots_period k t _ _ _ | exact Sec4_middleSlots_period k t _ _

theorem Sec4_compressionHoles_other (k t : ℕ) (L : List (Segment × ℕ)) (p : Segment × ℕ)
    {D : Segment} (hne : D ≠ p.1) :
    Sec4_compressionHoles k t (p :: L) D = Sec4_compressionHoles k t L D := by
  classical
  obtain ⟨E, j⟩ := p
  change D ≠ E at hne
  have he (i : ℕ) : (D, i) ∈ (E, j) :: L ↔ (D, i) ∈ L := by
    constructor
    · intro h
      exact (List.mem_cons.mp h).elim (fun h => (hne (Prod.mk.inj h).1).elim) id
    · exact List.mem_cons_of_mem _
  have hs : Sec4_compressionSlots k t ((E, j) :: L) D = Sec4_compressionSlots k t L D := by
    funext i
    unfold Sec4_compressionSlots
    congr 1
    · unfold Sec4_pendingSlots
      exact if_congr (and_congr Iff.rfl (he (i - 1))) rfl rfl
    · unfold Sec4_installedSlots
      exact if_congr (he i) rfl rfl
  exact congrArg (Sec4_segmentHoles k t D) hs

theorem Sec4_compressionHoles_step {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j + 1 < 2 * D.n)
    {done : List (Segment × ℕ)} (hnew : (D, j) ∉ done) :
    let A := Sec4_beforeCompressSlots k t D (j + 1)
    let B := Sec4_shiftedRightSlots k t D j
    A ⊆ Sec4_compressionHoles k t done D ∧ Disjoint B (Sec4_compressionHoles k t done D) ∧
      Sec4_compressionHoles k t ((D, j) :: done) D = (Sec4_compressionHoles k t done D \ A) ∪ B := by
  classical
  intro A B
  let right := Sec4_compressionSlots k t done D
  let right' := Sec4_compressionSlots k t ((D, j) :: done) D
  let mid := Function.update right (j + 1) (right (j + 1) \ A)
  have hsmall := Sec4_group_halfWidths hG hD
  have hL := Sec4_allSlots_inside hk hG (p := (D, j))
    (Sec4_mem_recutCells.mpr ⟨hD, show j < 2 * D.n by omega⟩)
  have hR := Sec4_allSlots_inside hk hG (p := (D, j + 1)) (Sec4_mem_recutCells.mpr ⟨hD, hj⟩)
  have hlRows := Sec4_rightSlots_rows k t D j
  have hrRows := Sec4_rightSlots_rows k t D (j + 1)
  have hright (i : ℕ) (hi : i < 2 * D.n) : right i ⊆ Sec4_coreSlots k t (D, i) :=
    Sec4_compressionSlots_inside hk hG hD done hi
  have hmid (i : ℕ) (hi : i < 2 * D.n) : mid i ⊆ Sec4_coreSlots k t (D, i) := by
    unfold mid
    by_cases h : i = j + 1
    · subst i
      rw [Function.update_self]
      exact sdiff_subset.trans (hright _ hi)
    · rw [Function.update_of_ne h]
      exact hright _ hi
  have ha : A ⊆ right (j + 1) := by
    unfold right Sec4_compressionSlots Sec4_pendingSlots
    simp only [Nat.add_sub_cancel, hnew, and_false, if_false]
    exact subset_union_left
  have hBempty : Sec4_installedSlots k t done D j = ∅ := if_neg hnew
  have pending_ne (i : ℕ) (hn : i ≠ j + 1) :
      Sec4_pendingSlots k t ((D, j) :: done) D i = Sec4_pendingSlots k t done D i := by
    unfold Sec4_pendingSlots
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hi, h⟩
      rcases List.mem_cons.mp h with he | he
      · have he' := (Prod.mk.inj he).2
        omega
      · exact ⟨hi, he⟩
    · exact fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
  have installed_ne (i : ℕ) (hn : i ≠ j) :
      Sec4_installedSlots k t ((D, j) :: done) D i = Sec4_installedSlots k t done D i := by
    simp [Sec4_installedSlots, hn]
  have pending_hit : Sec4_pendingSlots k t ((D, j) :: done) D (j + 1) = ∅ := by
    unfold Sec4_pendingSlots
    rw [if_pos ⟨Nat.zero_lt_succ j, by simpa only [Nat.add_sub_cancel] using
      (List.mem_cons_self : (D, j) ∈ (D, j) :: done)⟩]
  have pending_before : Sec4_pendingSlots k t done D (j + 1) = A := by
    unfold Sec4_pendingSlots
    exact if_neg (fun h => hnew (by simpa only [Nat.add_sub_cancel] using h.2))
  have hBd : Disjoint B (right j) := by
    unfold right Sec4_compressionSlots
    rw [hBempty, union_empty]
    have hd₀ := (Sec4_dHalf_bounds hsmall (by omega : j ≤ 2 * D.n)).2.1
    have hd₁ := (Sec4_dHalf_bounds hsmall hj.le).2.1
    have h := (Sec4_displacedSlots_disjoint_center (p := (D, j)) hd₀ hd₁).mono_right subset_union_right
    unfold Sec4_pendingSlots
    split_ifs
    · exact disjoint_empty _
    · exact h.symm
  have h1 : Sec4_segmentHoles k t D mid = Sec4_compressionHoles k t done D \ A := by
    have h := Sec4_segmentHoles_modify hk hG hD hj hright
      (fun i _ hn => Function.update_of_ne hn _ _) (A := A) (B := ∅) hR.2.1 hrRows.2.1
      (show mid (j + 1) = (right (j + 1) \ A) ∪ ∅ by simp [mid])
    simpa only [Sec4_compressionHoles, union_empty] using h
  have h2 : right' j = (mid j \ (∅ : Set TwoTorus)) ∪ B := by
    have hn : j ≠ j + 1 := by omega
    unfold mid
    rw [sdiff_empty, Function.update_of_ne hn]
    unfold right' right Sec4_compressionSlots
    rw [pending_ne j hn, hBempty, union_empty]
    unfold Sec4_installedSlots
    rw [if_pos List.mem_cons_self]
  have h3 : ∀ i < 2 * D.n, i ≠ j → right' i = mid i := by
    intro i hi hne
    unfold mid
    by_cases he : i = j + 1
    · subst i
      rw [Function.update_self]
      have hd : Disjoint (Sec4_installedSlots k t done D (j + 1)) A := by
        have h₀ := (Sec4_dHalf_bounds hsmall hj.le).2.1
        have h₁ := (Sec4_dHalf_bounds hsmall (by omega : j + 2 ≤ 2 * D.n)).2.1
        unfold Sec4_installedSlots
        split_ifs
        · exact ((Sec4_displacedSlots_disjoint_center (p := (D, j + 1)) h₀ h₁).mono_right
            subset_union_right).symm
        · exact empty_disjoint _
      have hd' : Sec4_installedSlots k t done D (j + 1) \ A = Sec4_installedSlots k t done D (j + 1) :=
        Subset.antisymm sdiff_subset (fun _ h => ⟨h, fun h' => Set.disjoint_left.mp hd h h'⟩)
      change Sec4_pendingSlots k t ((D, j) :: done) D (j + 1) ∪
          Sec4_installedSlots k t ((D, j) :: done) D (j + 1) =
        (Sec4_pendingSlots k t done D (j + 1) ∪ Sec4_installedSlots k t done D (j + 1)) \ A
      rw [pending_hit, empty_union, pending_before, union_sdiff_distrib, sdiff_self, empty_union, hd']
      exact installed_ne _ (by omega)
    · rw [Function.update_of_ne he]
      unfold right' right Sec4_compressionSlots
      rw [pending_ne i he, installed_ne i hne]
  refine ⟨fun z hz => mem_iUnion₂.mpr ⟨j + 1, hj, Or.inr (ha hz)⟩,
    Sec4_segmentHoles_disjoint_new hk hG hD (by omega) hright hL.2.2 hlRows.2.2 hBd, ?_⟩
  have h := Sec4_segmentHoles_modify hk hG hD (show j < 2 * D.n by omega) hmid h3
    (empty_subset _) (empty_subset _) h2
  rw [sdiff_empty, h1] at h
  exact h

end TwoThirds
