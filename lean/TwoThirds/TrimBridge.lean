import TwoThirds.TrimGroups
import TwoThirds.Sec4_TrimState
import TwoThirds.Sec4_TrimOrder

/-! ## From the three completed trim passes to the inputs of the group programs -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k J t : ℕ} {S : Input} {D : Segment} {j : ℕ} {X : Set TwoTorus} {flip : Bool}

theorem Trim_done_iff (hD : D ∈ S) :
    (D,j) ∈ (Sec4_trimTasks k t S).reverse.map Sec4_TrimTask.cell ++ [] ↔
      j ∈ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired := by
  rw [List.append_nil, List.mem_map]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨E,_,hm⟩ := List.mem_flatMap.mp ((Sec4_trimTasks_perm k t S).mem_iff.mp
      (List.mem_reverse.mp hp))
    obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hm
    have hd := (Sec4_trimTask_some he).1
    have e := Prod.mk.inj h
    have eq : E = D := hd.symm.trans e.1
    rw [eq] at hq he
    refine List.mem_filterMap.mpr ⟨q,hq,?_⟩
    cases q <;> simp [Sec4_trimTask] at he <;> subst p <;>
      simp [Sec4_TrimPiece.retired, Sec4_TrimTask.cell] at h ⊢ <;> exact h
  · intro hm
    obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hm
    have hw : ∃ p, Sec4_trimTask D q = some p ∧ p.cell = (D,j) := by
      cases q <;> simp_all [Sec4_TrimPiece.retired, Sec4_trimTask, Sec4_TrimTask.cell]
    obtain ⟨p,hp,h⟩ := hw
    exact ⟨p,List.mem_reverse.mpr ((Sec4_trimTasks_perm k t S).mem_iff.mpr
      (List.mem_flatMap.mpr ⟨D,hD,List.mem_filterMap.mpr ⟨q,hq,hp⟩⟩)),h⟩

theorem Trim_segment_in_span (hS : IsInput k t S) {E : Segment}
    (he : E ∈ Sec4_trimInput k t S) :
    spanLeft S ≤ E.left ∧ E.right k t ≤ spanRight k t S := by
  obtain ⟨D,hd,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp,h⟩ := List.mem_filterMap.mp hm
  cases p with
  | large | first | last => contradiction
  | keep i n =>
    change some (Sec4_subsegment k t D i n) = some E at h
    cases h
    have hn := (Sec4_trimPieces_keep hp).2.2
    have hρ := (Sec4_rho_pos k t).le
    refine ⟨(Sec4_spanLeft_le hS hd).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) hρ)), le_trans ?_ (Sec4_right_le_spanRight hS hd)⟩
    simp only [Sec4_subsegment, Segment.right]
    linarith only [mul_le_mul_of_nonneg_right
      (show (i : ℝ) + n ≤ D.n by exact_mod_cast hn) hρ]

theorem Trim_group_span (hS : IsInput k t S) {G : Input} (hG : G ∈ ChargeGroups k t S) :
    spanLeft S ≤ spanLeft G ∧ spanRight k t G ≤ spanRight k t S := by
  have hn := Sec4_group_ne_nil hG
  rw [Sec4_spanLeft_head hn, Sec4_spanRight_last k t hn]
  exact ⟨(Trim_segment_in_span hS (Sec4_group_mem hG (List.head_mem hn))).1,
    (Trim_segment_in_span hS (Sec4_group_mem hG (List.getLast_mem hn))).2⟩

theorem Trim_group_inputs (hS : IsInput k t S) (ha : Sec4_Aligned k t S)
    (hX : Sec4_TrimState k J t S flip ((Sec4_trimTasks k t S).reverse.map Sec4_TrimTask.cell ++ []) X) :
    TrimOff k J t (ChargeGroups k t S).flatten (spanLeft S) (spanRight k t S) X ∧
    ∀ G ∈ ChargeGroups k t S, Agrees k J t G X := by
  obtain ⟨hl,_,hr⟩ := Sec4_span_bounds hS
  have off := TrimOff.of_retired hS hl hr hX.gaps
    (fun D hd j hj hm => hX.finished D hd j hj ((Trim_done_iff hd).mpr hm))
  have inherited := Trim_inherit (k := k) (t := t) (S := S)
    (fun D hd j hj h => hX.cells D hd j hj (fun hm => h ((Trim_done_iff hd).mp hm)))
  refine ⟨by rwa [ChargeGroups, Sec4_groups_flatten], ?_⟩
  intro G hG
  have hi := (Sec4_trimGroup_ready hS ha hG).1
  refine Trim_agrees hi (fun D hd => inherited D (Sec4_group_mem hG hd)) ?_
  intro p hp
  have he := Trim_zip_group hG hp
  rw [ChargeGroups, Sec4_groups_flatten] at he
  obtain ⟨h₁,h₂⟩ := List.of_mem_zip he
  have hL := Trim_segment_in_span hS h₁
  have hR := Trim_segment_in_span hS (List.mem_of_mem_tail h₂)
  exact off _ _ (hL.1.trans (Sec4_segment_left_le_right _ _ _))
    ((Sec4_segment_left_le_right _ _ _).trans hR.2)
    (fun D hD => Sec4_gap_separated (Sec4_trimInput_order hS) hD he)

end TwoThirds
