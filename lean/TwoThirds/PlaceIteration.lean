import TwoThirds.PlaceSchedule

/-! ## Composition of consecutive compression programs -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k t : ℕ} {G : Input} {X : Set TwoTorus}
    {R : ℕ → Input → Set TwoTorus → List Move} {C : ℝ}

/-- The state records which pairs have been processed and the number of moves
charged to each right reserve. -/
def PlacePairStep (k t : ℕ) (G : Input) (R : ℕ → Input → Set TwoTorus → List Move)
    (C : ℝ) (State : List (Segment × ℕ) → (Segment × ℕ → ℕ) → Set TwoTorus → Prop) : Prop :=
  ∀ {p : Segment × ℕ} {done : List (Segment × ℕ)} {n : Segment × ℕ → ℕ} {Y : Set TwoTorus},
    p ∈ Place_pairs G → done ⊆ Place_pairs G → p ∉ done →
    n p ≤ 2 * Par.Lambda k → n (Place_next p) ≤ 2 * Par.Lambda k →
    (∀ q, n q ≤ 4 * Par.Lambda k) → State done n Y →
    ∃ (i j : ℕ) (m : Segment × ℕ → ℕ) (s : List RStep),
      i ≤ 2 * Par.Lambda k ∧ j ≤ 2 * Par.Lambda k ∧ Place_increase n m p i j ∧
      Sec4_FinishPhase k t G R Y ((↑(i+j) : ℝ) * (2 * Par.w k t))
        (C * (Par.Lambda k : ℝ) * Place_pairCost k t p) s ∧
      State (p::done) m (compose (runR R s Y) '' Y)

theorem Place_iteration (hG : Sec4_GroupInput k t G) (hC : 0 < C)
    {State : List (Segment × ℕ) → (Segment × ℕ → ℕ) → Set TwoTorus → Prop}
    (step : PlacePairStep k t G R C State) (hx : State [] (fun _ => 0) X) :
    ∃ (n : Segment × ℕ → ℕ) (s : List RStep),
      (∀ q ∈ Sec4_recutCells G, n q ≤ 4 * Par.Lambda k) ∧
      Sec4_FinishPhase k t G R X (Place_spent k t G n)
        ((2*C) * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) s ∧
      State (Place_pairs G).reverse n (compose (runR R s X) '' X) := by
  have loop (ps done : List (Segment × ℕ)) (n : Segment × ℕ → ℕ) (Y : Set TwoTorus)
      (hs : ps ⊆ Place_pairs G) (hd : done ⊆ Place_pairs G)
      (hn : ps.Nodup) (hdis : List.Disjoint ps done) (hc : Place_capacity k ps n)
      (hy : State done n Y) :
      ∃ (m : Segment × ℕ → ℕ) (s : List RStep),
        (∀ q ∈ Sec4_recutCells G, m q ≤ 4 * Par.Lambda k) ∧
        Sec4_FinishPhase k t G R Y (Place_spent k t G m - Place_spent k t G n)
          (C * (Par.Lambda k : ℝ) * (ps.map (Place_pairCost k t)).sum) s ∧
        State (ps.reverse ++ done) m (compose (runR R s Y) '' Y) := by
    induction ps generalizing done n Y with
    | nil =>
      refine ⟨n,[],?_,?_,?_⟩
      · intro q _
        have e := hc q
        simp at e
        omega
      · rw [sub_self]
        refine ⟨by simp,rfl,by simp,by simp [runR],?_⟩
        simp [Sec4_Exterior,runR,compose_nil,down]
      · simpa [runR,compose_nil] using hy
    | cons p ps ih =>
      have hp : p ∈ Place_pairs G := hs List.mem_cons_self
      obtain ⟨hl,hr,hall⟩ := hc.bounds
      obtain ⟨i,j,m,a,hi,hj,hm,ha,hy'⟩ := step hp hd (fun h => hdis List.mem_cons_self h)
        hl hr hall hy
      have hc' := hc.advance hn hi hj hm
      obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
      have hd' : p::done ⊆ Place_pairs G := by
        intro q h
        rcases List.mem_cons.mp h with rfl | h
        · exact hp
        exact hd h
      have hdis' : List.Disjoint ps (p::done) := by
        intro q hq hq'
        rcases List.mem_cons.mp hq' with rfl | h
        · exact hnot hq
        exact hdis (List.mem_cons_of_mem _ hq) h
      obtain ⟨m',b,hb,hb',hz⟩ := ih _ _ _ (fun _ h => hs (List.mem_cons_of_mem _ h))
        hd' hn hdis' hc' hy'
      refine ⟨m', a ++ b,hb,?_,?_⟩
      · rw [List.map_cons,List.sum_cons,mul_add]
        convert ha.append hb' using 1
        linarith only [hm.spent hG.1 hp]
      · rw [Sec4_runR_append, Sec4_compose_append_image, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact hz
  obtain ⟨n,s,hn,hp,hend⟩ := loop (Place_pairs G) [] _ X (fun _ h => h) (by simp)
    ((Sec4_recutCells_nodup hG.1).filter _) (by simp) (fun _ => Nat.zero_le _) hx
  have hz : Place_spent k t G (fun _ => 0) = 0 := by simp [Place_spent]
  rw [hz, sub_zero] at hp
  refine ⟨n,s,hn,⟨hp.child,hp.width,hp.own.trans ?_,hp.valid,hp.exterior⟩,?_⟩
  · have h := mul_le_mul_of_nonneg_left (Place_pairCost_bound hG)
      (show 0 ≤ C * (Par.Lambda k : ℝ) by positivity)
    linarith only [h]
  · simpa only [List.append_nil] using hend

end TwoThirds
