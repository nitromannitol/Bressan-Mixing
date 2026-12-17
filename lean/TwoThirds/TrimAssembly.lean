import TwoThirds.TrimBridge
import TwoThirds.Sec4_TrimRun
import TwoThirds.GroupMendPattern
import TwoThirds.PermuteBits3
import TwoThirds.ChargeRecursion

/-! ## The whole refinement at a nonterminal index -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k J t : ℕ} {S : Input} {X : Set TwoTorus} {flip : Bool}
  {R : ℕ → Input → Set TwoTorus → List Move} {s ss : List RStep} {A B : ℝ}

theorem Trim_zero (h : ∀ u T, RStep.call u T ∈ s → ∀ D ∈ T, ∀ j < D.n, D.b j = 0) :
    (s.map (ChargeFinish k t)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  cases p with
  | move => rfl
  | call u T =>
    rw [ChargeFinish]
    split
    · apply List.sum_eq_zero
      intro y hy
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hy
      exact Finset.sum_eq_zero fun j hj => h u T hp D hd j (Finset.mem_range.mp hj)
    · rfl

theorem ChargeGroup.nonneg {G : Input} (h : IsInput k t G) : 0 ≤ ChargeGroup k t G := by
  have := Sec4_groupGapWidth_nonneg h
  have := Sec4_chargeHoles_nonneg h
  have := ChargeCells_nonneg G
  have := Sec4_H_pos k t
  have := Sec4_rho_pos k t
  have := Cost_w_pos k t
  have := Cost_m_pos k
  unfold ChargeGroup
  positivity

theorem Trim_combine (hA : 0 < A) (hB : 0 < B) (hS : IsInput k t S) (ha : Sec4_Aligned k t S)
    (h : Sec4_TrimProgram A k J t S flip [] (Sec4_trimTasks k t S) R X s)
    (hg : TrimProduct B k J t (ChargeGroups k t S) (spanLeft S) (spanRight k t S)
      R (compose (runR R s X) '' X) ss) :
    ChargeLocal (A+B) k t S (s ++ ss) ∧
      (∀ μ ∈ runR R (s ++ ss) X, μ.Valid) ∧ PropA k J t S X (runR R (s ++ ss) X) ∧
      PropB k t S (runR R (s ++ ss) X) := by
  have hready : ∀ G ∈ ChargeGroups k t S, Sec4_GroupInput k t G :=
    fun _ hG => Sec4_trimGroup_ready hS ha hG
  have hw : ((Sec4_trimTasks k t S).map (Sec4_TrimTask.width k t)).sum +
      activeWidth k t (ChargeGroups k t S).flatten = activeWidth k t S := by
    rw [ChargeGroups, Sec4_groups_flatten]
    exact Sec4_trimTasks_width k t S
  refine ⟨⟨hready, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u T hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hu,hi,hT,hn,_,hw⟩ := h.child u T hm
      exact ⟨hi,hT,.inr ⟨hu,hn,hw⟩⟩
    · exact hg.child u T hm
  · rw [List.map_append, List.sum_append, h.width, hg.width, hw]
  · rw [List.filterMap_append, Sec4_finishPhase_next_nil (fun u T hm => (h.child u T hm).1),
      List.nil_append, hg.retained]
  · have hz : (s.map (ChargeFinish k t)).sum = 0 :=
      Trim_zero (fun u T hm => (h.child u T hm).2.2.2.2.1)
    rw [List.map_append, List.sum_append, hz, zero_add]
    exact hg.initial
  · rw [List.map_append, List.sum_append, ChargeOwn]
    have hc := h.own
    rw [Sec4_trimTasks_count] at hc
    have hn : 0 ≤ ((ChargeGroups k t S).map (ChargeGroup k t)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hx
      exact ChargeGroup.nonneg (hready G hG).1
    have hm := ChargeRetired.nonneg k t S
    have hp := Sec4_rho_pos k t
    have hnn : 0 ≤ B * (Par.Lambda k : ℝ)^2 * Par.rho k t * ChargeRetired k t S := by positivity
    linarith only [hc, hg.own, hnn, mul_nonneg hA.le hn]
  · rw [Sec4_runR_append]
    exact fun μ hm => (List.mem_append.mp hm).elim (h.valid μ) (hg.valid μ)
  · rw [PropA, Sec4_runR_append, Sec4_compose_append_image]
    exact hg.finish
  · have he := h.exterior.append hg.exterior
    rw [← add_div, ← mul_add, hw] at he
    rw [Sec4_runR_append]
    exact he

theorem construction_of_phases (hEdge : Sec4_EdgesPhase) (hGather : Sec4_GatherPhase) :
    ChargeConstruction := by
  obtain ⟨A,hA,trim⟩ := Sec4_runTrim lemma_2_2_a
  obtain ⟨B,hB,k₀,group⟩ := Sec4_group_program hEdge Sec4_group_slide_mend hGather
  refine ⟨A+B,add_pos hA hB,max k₀ 2,?_⟩
  intro k J t hk ht S X hS ha hx R hR hv
  have hQ := Sec4_Q_eq k
  obtain ⟨flip,s,hs⟩ := trim (by omega) ht hS ha hx (hR _ (by omega) (by omega))
  obtain ⟨hoff,hx'⟩ := Trim_group_inputs hS ha hs.state
  obtain ⟨hl,_,hr⟩ := Sec4_span_bounds hS
  obtain ⟨ss,hss⟩ := TrimProduct.run (C := B) (R := R) (Gs := ChargeGroups k t S) ht
    (fun _ _ hi hy => group (by omega) ht hi hy hR hv)
    (fun _ hm => Sec4_trimGroup_ready hS ha hm)
    (Sec4_group_spans_order (Sec4_trimInput_order hS)) hl hr
    (fun _ hm => Trim_group_span hS hm) hx' hoff
  exact ⟨_, Trim_combine hA hB hS ha hs hss⟩

theorem section_4_of_phases (hEdge : Sec4_EdgesPhase) (hGather : Sec4_GatherPhase) :
    section_4_statement :=
  section_4_of_construction (construction_of_phases hEdge hGather)

end TwoThirds
