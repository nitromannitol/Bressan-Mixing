import TwoThirds.TrimInherited
import TwoThirds.Sec4_GroupProgram
import TwoThirds.Edge17

/-! ## Executing the groups in order

The induction advances the left endpoint of the unfinished interval.
An entire group translates the remaining groups by a period of both their
checkerboards and the final stripes.
-/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus column)

structure TrimProduct (C : ℝ) (k J t : ℕ) (Gs : List Input) (a b : ℝ)
    (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus) (ss : List RStep) : Prop where
  child : ∀ u T, RStep.call u T ∈ ss → IsInput k u T ∧ Sec4_Aligned k u T ∧
    (u = t + 1 ∨ (u = t + Par.Q k ∧ T.length = 1 ∧ Par.e k t ≤ activeWidth k u T))
  width : (ss.map (RStep.width k)).sum = activeWidth k t Gs.flatten
  retained : ss.filterMap (ChargeNext t) = Gs.map (Sec4_nextGroup k t)
  initial : (ss.map (ChargeFinish k t)).sum ≤ (Gs.map (ChargeBirth k t)).sum
  own : (ss.map Sec4_stepCost).sum ≤ C * (Gs.map (ChargeGroup k t)).sum
  valid : ∀ μ ∈ runR R ss X, μ.Valid
  finish : AgreeOn (compose (runR R ss X) '' X) (Par.F k J) (column a b)
  exterior : Sec4_Exterior a b (Par.V k * activeWidth k t Gs.flatten / 2) (runR R ss X)

variable {C : ℝ} {k J t : ℕ} {a b : ℝ} {G : Input} {Gs : List Input}
  {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus} {s ss : List RStep}

theorem TrimProduct.cons (hG : IsInput k t G) (ha : 0 ≤ a) (hl : a ≤ spanLeft G)
    (hr : spanRight k t G ≤ b)
    (hgap : AgreeOn X (Par.F k J) (column a (spanLeft G)))
    (h : Sec4_GroupProgram C k J t G R X s)
    (h' : TrimProduct C k J t Gs (spanRight k t G) b R (compose (runR R s X) '' X) ss) :
    TrimProduct C k J t (G :: Gs) a b R X (s ++ ss) := by
  have he : Sec4_Exterior (spanLeft G) (spanRight k t G)
      (Par.V k * activeWidth k t G / 2) (runR R s X) := h.exterior
  have hw : activeWidth k t (G :: Gs).flatten =
      activeWidth k t G + activeWidth k t Gs.flatten := by
    simp only [activeWidth, List.flatten_cons, List.map_append, List.sum_append]
  obtain ⟨_, hspan, h₁⟩ := Sec4_span_bounds hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u T hm
    exact (List.mem_append.mp hm).elim (h.child u T) (h'.child u T)
  · rw [List.map_append, List.sum_append, h.width, h'.width, hw]
  · rw [List.filterMap_append, h.retained, h'.retained, List.map_cons, List.singleton_append]
  · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact add_le_add h.initial h'.initial
  · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, mul_add]
    exact add_le_add h.own h'.own
  · rw [Sec4_runR_append]
    exact fun μ hm => (List.mem_append.mp hm).elim (h.valid μ) (h'.valid μ)
  · rw [Sec4_runR_append, Sec4_compose_append_image]
    have hh := he.agreeLeft h.valid ha le_rfl (hspan.trans h₁) hgap
    have hg := Edge_column_cat hh h.finish
    exact Edge_column_cat (h'.exterior.agreeLeft h'.valid ha le_rfl h₁ hg) h'.finish
  · rw [Sec4_runR_append, hw, mul_add, add_div]
    exact (he.enlarge hl hr).append (h'.exterior.enlarge (hl.trans hspan) le_rfl)

theorem TrimProduct.run (ht : t < J)
    (step : ∀ (G : Input) (X : Set TwoTorus), Sec4_GroupInput k t G → Agrees k J t G X →
      ∃ ss, Sec4_GroupProgram C k J t G R X ss)
    (hg : ∀ G ∈ Gs, Sec4_GroupInput k t G)
    (ho : Gs.Pairwise fun G T => spanRight k t G < spanLeft T)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hi : ∀ G ∈ Gs, a ≤ spanLeft G ∧ spanRight k t G ≤ b)
    (hx : ∀ G ∈ Gs, Agrees k J t G X)
    (hoff : TrimOff k J t Gs.flatten a b X) :
    ∃ ss, TrimProduct C k J t Gs a b R X ss := by
  induction Gs generalizing a X with
  | nil =>
    have h := hoff a b le_rfl le_rfl (by simp)
    refine ⟨[], by simp, by simp [activeWidth], by simp, by simp, by simp, by simp [runR],
      ?_, ?_⟩
    · simpa [runR, compose_nil] using h
    · simp [Sec4_Exterior, runR, compose_nil, activeWidth, down]
  | cons G Gs ih =>
    have hG := hg G List.mem_cons_self
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp ho
    obtain ⟨hl,hr⟩ := hi G List.mem_cons_self
    obtain ⟨_,hspan,_⟩ := Sec4_span_bounds hG.1
    have h₀ := ha.trans (hl.trans hspan)
    have hgap : AgreeOn X (Par.F k J) (column a (spanLeft G)) := by
      refine hoff _ _ le_rfl (hspan.trans hr) ?_
      intro D hd
      obtain ⟨T,hT,hD⟩ := List.mem_flatten.mp hd
      have e := Sec4_spanLeft_le (hg T hT).1 hD
      rcases List.mem_cons.mp hT with rfl | hT
      · exact Or.inr e
      · exact Or.inr (hspan.trans ((hhead _ hT).le.trans e))
    obtain ⟨s,hs⟩ := step G X hG (hx G List.mem_cons_self)
    let Y := compose (runR R s X) '' X
    have he : Sec4_Exterior (spanLeft G) (spanRight k t G)
        (Par.V k * activeWidth k t G / 2) (runR R s X) := hs.exterior
    have hd := Trim_shift hG.1
    have hg' : ∀ T ∈ Gs, Sec4_GroupInput k t T := fun T hm => hg T (List.mem_cons_of_mem _ hm)
    have hx' : ∀ T ∈ Gs, Agrees k J t T Y := by
      intro T hm
      exact he.keepInputRight hs.valid (by omega) hd h₀ (hg' T hm).1 (hhead _ hm).le
        (hx T (List.mem_cons_of_mem _ hm))
    have off : TrimOff k J t Gs.flatten (spanRight k t G) b Y := by
      intro u v hu hv h
      refine he.agreeRight_of_period hs.valid h₀ hu (hv.trans hb)
        (Sec4_preserve_F (Sec4_H_shift_tau (by omega) hd)) (hoff _ _ ((hl.trans hspan).trans hu) hv ?_)
      intro D hm
      rw [List.flatten_cons, List.mem_append] at hm
      exact hm.elim (fun hD => .inl ((Sec4_right_le_spanRight hG.1 hD).trans hu)) (h D)
    obtain ⟨ss,hss⟩ := ih hg' htail h₀
      (fun T hm => ⟨(hhead _ hm).le,(hi T (List.mem_cons_of_mem _ hm)).2⟩) hx' off
    exact ⟨_, TrimProduct.cons hG.1 ha hl hr hgap hs hss⟩

end TwoThirds
