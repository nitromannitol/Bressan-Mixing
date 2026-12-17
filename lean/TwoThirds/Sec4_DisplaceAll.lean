import TwoThirds.Sec4_DisplacementModel
import TwoThirds.Sec4_ProfileExchange
import TwoThirds.Sec4_HoleUpdate

/-!
# Displacing the old finished halves at every center

The schedule is the recut cells in spatial order. Each center keeps its own
finished material on the complementary rows and both reserves keep their colors.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

private def Sec4_displacementHoles (k t : ℕ) (done : List (Segment × ℕ)) (D : Segment) : Set TwoTorus :=
  by
    classical
    exact Sec4_segmentHoles k t D fun j =>
      if (D, j) ∈ done then Sec4_beforeCompressSlots k t D j else Sec4_oldRightSlots k t D j

theorem Sec4_displaceOne {k J t : ℕ} (hk : 5 ≤ k) (ht : t ≤ J + Par.Q k) {G : Input}
    (hG : Sec4_GroupInput k t G) {flip : Bool} {done : List (Segment × ℕ)} {X : Set TwoTorus}
    (hX : Sec4_SegmentProfile k J t G flip (Sec4_displacementHoles k t done) (fun _ => 0) X)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) (hp' : p ∉ done) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 80 * Sec4_reserveDistance k t p.1 p.2 ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      Sec4_SegmentProfile k J t G flip (Sec4_displacementHoles k t (p :: done)) (fun _ => 0)
        (compose ms '' X) := by
  classical
  obtain ⟨D, j⟩ := p
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  change j < 2 * D.n at hj
  have hsmall := Sec4_group_halfWidths hG hD
  have hD' := hG.1.2.1 D hD
  obtain ⟨ms, hv, hc, hlocal, hmap⟩ := Sec4_displaceHalves_program hk hD'.2.1 hD'.2.2.1 hsmall hj
  obtain ⟨hex, hcolor, hheight⟩ := Sec4_displacementModel hk hG hD hj flip
  let old := Sec4_oldRightSlots k t D j
  let new := Sec4_beforeCompressSlots k t D j
  let right := fun i => if (D, i) ∈ done then Sec4_beforeCompressSlots k t D i else Sec4_oldRightSlots k t D i
  let right' := fun i => if (D, i) ∈ (D, j) :: done then
    Sec4_beforeCompressSlots k t D i else Sec4_oldRightSlots k t D i
  have hright (i : ℕ) (hi : i < 2 * D.n) : right i ⊆ Sec4_coreSlots k t (D, i) := by
    have h := Sec4_allSlots_inside hk hG (p := (D, i)) (Sec4_mem_recutCells.mpr ⟨hD, hi⟩)
    by_cases hi' : (D, i) ∈ done
    · simpa only [right, if_pos hi'] using h.2.1
    · simpa only [right, if_neg hi'] using h.1
  have hright' (i : ℕ) (_ : i < 2 * D.n) (hne : i ≠ j) : right' i = right i := by
    simp [right', right, hne]
  have heq : right j = old := if_neg hp'
  have heq' : right' j = new := if_pos List.mem_cons_self
  have hor := Sec4_rightSlots_rows k t D j
  have hrow : right j ⊆ rowsR (Par.H k t) := heq ▸ hor.1
  have hupdate := Sec4_segmentHoles_switch hk hG hD hj hright hright' hrow
  rw [heq, heq'] at hupdate
  have ha : old ⊆ Sec4_displacementHoles k t done D := by
    intro z hz
    have hrz : z ∈ right j := by rwa [heq]
    exact mem_iUnion₂.mpr ⟨j, hj, Or.inr hrz⟩
  have hcore := Sec4_allSlots_inside hk hG hp
  have hdb := Sec4_displacedSlots_disjoint_center (Sec4_dHalf_bounds hsmall hj.le).2.1
    (Sec4_dHalf_bounds hsmall (Nat.succ_le_of_lt hj)).2.1
  have hdis := Sec4_segmentHoles_disjoint_new hk hG hD hj hright hcore.2.1 hor.2.1
    (heq ▸ hdb.mono_right subset_union_left)
  have hP (T : Segment) (_ : T ∈ G) :
      Sec4_VerticalPeriodic (Par.H k t) (Sec4_displacementHoles k t ((D, j) :: done) T) := by
    apply Sec4_periodic_segmentHoles
    intro i
    split_ifs
    · exact Sec4_displacedSlots_period k t _ _ _
    · exact Sec4_middleSlots_period k t _ _
  have hs₀ := Sec4_coreSlots_in_segment hk hG hp
  have hi := Sec4_reserve_inside hk hsmall hj
  have ⟨hL, hR⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  have hR' : D.left + ((j : ℝ) + 1) * (Par.rho k t / 2) ≤ spanRight k t G := by
    simpa only [Sec4_recutLeft, Nat.cast_add, Nat.cast_one] using
      hR.trans (Sec4_right_le_spanRight hG.1 hD)
  have hfixed := hlocal.mono
    ((Sec4_spanLeft_le hG.1 hD).trans (hL.trans (hi.1.le.trans (le_add_of_nonneg_right (Sec4_g_pos k t).le))))
    ((le_add_of_nonneg_right (Sec4_g_pos k t).le).trans (hi.2.le.trans hR'))
  obtain ⟨h₀, _, h₁⟩ := Sec4_span_bounds hG.1
  refine ⟨ms, hv, hc, Sec4_Exterior.of_fix h₀ h₁ hfixed, ?_⟩
  apply Sec4_profileExchange ht hX hex ha hdis (hcore.1.trans hs₀) (hcore.2.1.trans hs₀)
    hcolor hheight hupdate ?_ hP ?_ ?_ ?_ (E := ∅) MeasurableSet.empty ?_ ?_
    hv ?_ (by simp) (by simp)
  · intro T hT hne
    unfold Sec4_displacementHoles Sec4_segmentHoles
    simp [hne]
  · exact fun T hT hn => (Sec4_coreSlots_avoid_other_segment hk hG hp hT hn).mono_right
      (union_subset hcore.1 hcore.2.1)
  · exact fun gap hgap => (Sec4_coreSlots_avoid_gap hk hG hp hgap).mono_right
      (union_subset hcore.1 hcore.2.1)
  · simp
  · simp
  · simp
  · filter_upwards [hmap] with z hz _
    exact ⟨⟨0, by simpa [up] using hz⟩, by simp⟩

theorem Sec4_displaceAll {k J t : ℕ} (hk : 5 ≤ k) (ht : t ≤ J + Par.Q k) {G : Input}
    (hG : Sec4_GroupInput k t G) {flip : Bool} {X : Set TwoTorus}
    (hX : Sec4_SegmentProfile k J t G flip
      (fun D => Sec4_segmentHoles k t D (Sec4_oldRightSlots k t D)) (fun _ => 0) X) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 80 * Sec4_reserveDistanceSum k t G ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      Sec4_SegmentProfile k J t G flip
        (fun D => Sec4_segmentHoles k t D (Sec4_beforeCompressSlots k t D)) (fun _ => 0)
        (compose ms '' X) := by
  have loop (todo done : List (Segment × ℕ)) (Y : Set TwoTorus)
      (hTodo : ∀ p ∈ todo, p ∈ Sec4_recutCells G) (hnd : todo.Nodup)
      (hdis : List.Disjoint todo done)
      (hY : Sec4_SegmentProfile k J t G flip (Sec4_displacementHoles k t done) (fun _ => 0) Y) :
      ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
        totalCost ms ≤ 80 * (todo.map fun p => Sec4_reserveDistance k t p.1 p.2).sum ∧
        Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
        Sec4_SegmentProfile k J t G flip (Sec4_displacementHoles k t (todo.reverse ++ done)) (fun _ => 0)
          (compose ms '' Y) := by
    induction todo generalizing done Y with
    | nil =>
      exact ⟨[], by simp, by simp [totalCost_nil], by simp [Sec4_Exterior, down, compose_nil],
        by simpa [compose_nil] using hY⟩
    | cons p ps ih =>
      obtain ⟨hp, hn⟩ := List.nodup_cons.mp hnd
      obtain ⟨a, hav, hac, hae, hA⟩ := Sec4_displaceOne hk ht hG hY
        (hTodo p List.mem_cons_self) (fun h => hdis List.mem_cons_self h)
      have hdis' : List.Disjoint ps (p :: done) := by
        intro q hq he
        rcases List.mem_cons.mp he with rfl | h
        · exact hp hq
        · exact hdis (List.mem_cons_of_mem _ hq) h
      obtain ⟨b, hbv, hbc, hbe, hB⟩ := ih (p :: done) _ (fun q hq => hTodo q (List.mem_cons_of_mem _ hq)) hn hdis' hA
      refine ⟨a ++ b, ?_, ?_, by simpa only [add_zero] using hae.append hbe, ?_⟩
      · exact fun μ hμ => (List.mem_append.mp hμ).elim (hav μ) (hbv μ)
      · rw [totalCost_append, List.map_cons, List.sum_cons, mul_add]
        exact add_le_add hac hbc
      · rwa [Sec4_compose_append_image, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hstart : Sec4_displacementHoles k t [] =
      (fun D => Sec4_segmentHoles k t D (Sec4_oldRightSlots k t D)) := by
    funext D
    simp [Sec4_displacementHoles]
  obtain ⟨ms, hv, hc, he, hprofile⟩ := loop (Sec4_recutCells G) [] X (fun _ h => h)
    (Sec4_recutCells_nodup hG.1) (by simp [List.Disjoint]) (hstart.symm ▸ hX)
  rw [Sec4_recutCells_distance] at hc
  refine ⟨ms, hv, hc, he, ⟨hprofile.gaps, ?_, hprofile.left, hprofile.right⟩⟩
  intro D hD
  have hfinal : Sec4_displacementHoles k t ((Sec4_recutCells G).reverse ++ []) D =
      Sec4_segmentHoles k t D (Sec4_beforeCompressSlots k t D) := by
    ext z
    simp only [Sec4_displacementHoles, Sec4_segmentHoles, mem_iUnion, List.append_nil, List.mem_reverse]
    exact exists_congr fun j => exists_congr fun hj => by
      have hm : (D, j) ∈ (Sec4_recutCells G).reverse ++ [] := by
        simp only [List.append_nil, List.mem_reverse]
        exact Sec4_mem_recutCells.mpr ⟨hD, hj⟩
      rw [if_pos hm]
  have h := hprofile.profile D hD
  rwa [hfinal] at h

end TwoThirds
