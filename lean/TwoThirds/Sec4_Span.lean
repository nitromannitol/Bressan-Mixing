import TwoThirds.Sec4_Preservation
import TwoThirds.Sec4_TrimLayout

/-!
# The spans of inputs and groups

Every segment and gap of an input lies in its span. The groups of a trimmed input
have disjoint spans in left-to-right order. A completed earlier group acts by a
periodic vertical shift on all the agreement regions of a later group.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Sec4_segment_left_le_right (k t : ℕ) (D : Segment) : D.left ≤ D.right k t :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Sec4_rho_pos k t).le)

theorem Sec4_spanLeft_head {S : Input} (hS : S ≠ []) :
    spanLeft S = (S.head hS).left := by
  cases S with
  | nil => exact (hS rfl).elim
  | cons D S => rfl

theorem Sec4_spanRight_last (k t : ℕ) {S : Input} (hS : S ≠ []) :
    spanRight k t S = (S.getLast hS).right k t := by
  simp only [spanRight, List.getLastD_eq_getLast?, List.getLast?_map,
    List.getLast?_eq_some_getLast hS, Option.map_some, Option.getD_some]

theorem Sec4_spanLeft_le {k t : ℕ} {S : Input} (hS : IsInput k t S)
    {D : Segment} (hD : D ∈ S) : spanLeft S ≤ D.left := by
  cases S with
  | nil => simp at hD
  | cons E S =>
    rcases List.mem_cons.mp hD with rfl | hD
    · rfl
    · exact (Sec4_segment_left_le_right k t E).trans
        ((List.pairwise_cons.mp hS.2.2).1 D hD).le

theorem Sec4_right_le_spanRight {k t : ℕ} {S : Input} (hS : IsInput k t S)
    {D : Segment} (hD : D ∈ S) : D.right k t ≤ spanRight k t S := by
  rw [Sec4_spanRight_last k t hS.1]
  have h : S.Pairwise (fun A B => A.right k t ≤ B.right k t) :=
    hS.2.2.imp (fun {_ B} h => h.le.trans (Sec4_segment_left_le_right k t B))
  exact h.rel_getLast_of_rel_getLast_getLast hD le_rfl

theorem Sec4_span_bounds {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    0 ≤ spanLeft S ∧ spanLeft S ≤ spanRight k t S ∧ spanRight k t S ≤ 1 := by
  have hhead := hS.2.1 _ (List.head_mem hS.1)
  have hlast := hS.2.1 _ (List.getLast_mem hS.1)
  have h := Sec4_right_le_spanRight hS (List.head_mem hS.1)
  rw [Sec4_spanLeft_head hS.1]
  exact ⟨hhead.2.1, (Sec4_segment_left_le_right _ _ _).trans h,
    by simpa only [Sec4_spanRight_last k t hS.1] using hlast.2.2.1⟩

theorem Sec4_group_spans_order {k t : ℕ} {S : Input}
    (hS : (Sec4_trimInput k t S).Pairwise (fun D E => D.right k t < E.left)) :
    (Sec4_groups k t (Sec4_trimInput k t S)).Pairwise
      (fun G G' => spanRight k t G < spanLeft G') := by
  have h := hS
  rw [← Sec4_groups_flatten k t (Sec4_trimInput k t S), List.pairwise_flatten] at h
  refine h.2.imp_of_mem ?_
  intro G G' hG hG' h
  have hGne := Sec4_group_ne_nil hG
  have hG'ne := Sec4_group_ne_nil hG'
  rw [Sec4_spanRight_last k t hGne, Sec4_spanLeft_head hG'ne]
  exact h _ (List.getLast_mem hGne) _ (List.head_mem hG'ne)

theorem Sec4_column_mono {a b x y : ℝ} (hx : x ≤ a) (hy : b ≤ y) :
    column a b ⊆ column x y := by
  rintro z ⟨t, ht, he⟩
  exact ⟨t, ⟨hx.trans ht.1, ht.2.trans hy⟩, he⟩

theorem Sec4_finishedColumn_subspan {k t : ℕ} {S : Input}
    (hS : IsInput k t S) {D : Segment} (hD : D ∈ S) {j : ℕ} (hj : j < D.n) :
    finishedColumn k t D j ⊆ column (spanLeft S) (spanRight k t S) := by
  have hB := ((hS.2.1 D hD).2.2.2 j hj).2.2
  have hρ := Sec4_rho_pos k t
  have hjN : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
  apply Sec4_column_mono
  · apply (Sec4_spanLeft_le hS hD).trans
    linarith [mul_nonneg (Nat.cast_nonneg j) hρ.le]
  · apply le_trans _ (Sec4_right_le_spanRight hS hD)
    unfold Segment.right
    linarith [mul_le_mul_of_nonneg_right hjN hρ.le]

theorem Sec4_gap_subspan {k t : ℕ} {S : Input} (hS : IsInput k t S)
    {p : Segment × Segment} (hp : p ∈ S.zip S.tail) :
    column (p.1.right k t) p.2.left ⊆ column (spanLeft S) (spanRight k t S) := by
  obtain ⟨h₀, h₁⟩ := List.of_mem_zip hp
  exact Sec4_column_mono ((Sec4_spanLeft_le hS h₀).trans (Sec4_segment_left_le_right _ _ _))
    ((Sec4_segment_left_le_right _ _ _).trans (Sec4_right_le_spanRight hS (List.mem_of_mem_tail h₁)))

theorem Sec4_ordinary_subspan {k t : ℕ} {S : Input} (hS : IsInput k t S)
    {D : Segment} (hD : D ∈ S) :
    ordinaryPart k t D ⊆ column (spanLeft S) (spanRight k t S) :=
  sdiff_subset.trans (Sec4_column_mono (Sec4_spanLeft_le hS hD) (Sec4_right_le_spanRight hS hD))

/-- Transfer agreement on any vertically invariant region in a disjoint column. -/
theorem Sec4_Exterior.agreeRightWithin {x y d a b : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (hy : 0 ≤ y) (ha : y ≤ a) (hb : b ≤ 1)
    {E X P : Set TwoTorus} (hE : E ⊆ column a b)
    (hvert : ∀ z, up d z ∈ E ↔ z ∈ E) (hP : ∀ z, up d z ∈ P ↔ z ∈ P)
    (hX : AgreeOn X P E) : AgreeOn (compose ms '' X) P E := by
  have he' := he.agreeRight hv hy ha hb (show AgreeOn X X (column a b) by simp [AgreeOn])
  have ht := Edge_agree_up d hvert hX
  rw [show {z | up d z ∈ P} = P from Set.ext hP] at ht
  exact Edge_agree_trans (Edge_agree_mono he' hE) ht

/-- An earlier finished group preserves the agreement of any later group. -/
theorem Sec4_Exterior.keepInputRight {k J t : ℕ} {S : Input} {x y d : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (ht : t ≤ J + Par.Q k) (hd : Sec4_Mul (Par.H k t) d) (hy : 0 ≤ y)
    (hS : IsInput k t S) (hspan : y ≤ spanLeft S)
    {X : Set TwoTorus} (hX : Agrees k J t S X) :
    Agrees k J t S (compose ms '' X) := by
  have hF := Sec4_preserve_F (Sec4_H_shift_tau ht hd)
  have hR := (Sec4_span_bounds hS).2.2
  have ho (D : Segment) (hD : D ∈ S) (flip : Bool)
      (h : AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
        (ordinaryPart k t D)) :
      AgreeOn (compose ms '' X) (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
        (ordinaryPart k t D) :=
    he.agreeRightWithin hv hy hspan hR (Sec4_ordinary_subspan hS hD)
      (fun _ => by simp only [ordinaryPart, mem_sdiff, mem_iUnion, finishedColumn, up]; rfl)
      (Sec4_period_orient (Sec4_period_checker hd) flip) h
  refine ⟨fun D hD j hj => he.agreeRightWithin hv hy hspan hR (Sec4_finishedColumn_subspan hS hD hj)
      (fun _ => Iff.rfl) hF (hX.1 D hD j hj),
    fun p hp => he.agreeRightWithin hv hy hspan hR (Sec4_gap_subspan hS hp)
      (fun _ => Iff.rfl) hF (hX.2.1 p hp), ?_⟩
  rcases hX.2.2 with h | h
  · exact Or.inl fun D hD => ho D hD false (h D hD)
  · exact Or.inr fun D hD => ho D hD true (h D hD)

end TwoThirds
