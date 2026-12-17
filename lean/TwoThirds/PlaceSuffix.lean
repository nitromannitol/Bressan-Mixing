import TwoThirds.PlaceCompression
import TwoThirds.PlaceOne

/-! ## Finishing the unused suffix of every right reserve -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def Place_unused (k t : ℕ) (n : Segment × ℕ → ℕ) (p : Segment × ℕ) : ℝ :=
  Par.g k t - n p * (2 * Par.w k t)

theorem Place_suffix :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}
      {R : ℕ → Input → Set TwoTorus → List Move} {n : Segment × ℕ → ℕ},
      5 ≤ k → t < J → Sec4_GroupInput k t G →
      (∀ p ∈ Sec4_recutCells G, n p ≤ 4 * Par.Lambda k) →
      Sec4_RightReserveState k J t G flip n [] X →
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
      ∃ ss, Sec4_FinishPhase k t G R X
        (((Sec4_recutCells G).map (Place_unused k t n)).sum)
        (C * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) ss ∧
        PlaceReady k J t G flip (compose (runR R ss X) '' X) := by
  obtain ⟨C, hC, finish⟩ := Sec4_finishReserveRemainder
  refine ⟨C,hC,?_⟩
  intro k J t G flip X R n hk ht hG hn hX hR
  have loop (todo done : List (Segment × ℕ)) (Y : Set TwoTorus)
      (hs : todo ⊆ Sec4_recutCells G) (hd : done ⊆ Sec4_recutCells G)
      (hnd : todo.Nodup) (hdis : List.Disjoint todo done)
      (hY : Sec4_RightReserveState k J t G flip n done Y) :
      ∃ ss, Sec4_FinishPhase k t G R Y ((todo.map (Place_unused k t n)).sum)
          (C * (Par.Lambda k : ℝ) * (todo.map fun p => Sec4_reserveDistance k t p.1 p.2).sum) ss ∧
        Sec4_RightReserveState k J t G flip n (todo.reverse ++ done) (compose (runR R ss Y) '' Y) := by
    induction todo generalizing done Y with
    | nil =>
      refine ⟨[],⟨by simp,rfl,by simp,by simp [runR],?_⟩,?_⟩
      · simp [Sec4_Exterior,runR,compose_nil,down]
      · simpa [runR,compose_nil] using hY
    | cons p ps ih =>
      obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hnd
      have hp : p ∈ Sec4_recutCells G := hs List.mem_cons_self
      obtain ⟨hD,hj⟩ := Sec4_mem_recutCells.mp hp
      have hw := Sec4_group_halfWidths hG hD
      obtain ⟨ha,hu,hd',hv,hb⟩ := Place_geometry hk hG hD hj
      obtain ⟨hl,hr⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
      have hg := Sec4_g_pos k t
      have hq : Par.g k t ≤ Sec4_reserveDistance k t p.1 p.2 := by
        unfold Sec4_reserveDistance
        linarith [(Sec4_dHalf_bounds hw hj.le).2.1]
      have heρ : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
        (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from
          ⟨2, by simp⟩).trans (Sec4_rhoQ_e k t)
      have hgrid := (heρ.trans (Sec4_half_w_mul_e k t)).trans
        (Sec4_reserve_centers_aligned (hG.2.1 _ hD) hw hj).2
      have hx : Sec4_recutLeft k t p.1 p.2 ≤ Sec4_reserveRight k t p.1 p.2 := by linarith
      obtain ⟨a,_,hc,hwid,hcost,hf⟩ := finish (J := J) (by omega) (hn p hp)
        ((hG.1.2.1 _ hD).2.1.trans (hl.trans hx))
        (hb.trans (hr.trans (hG.1.2.1 _ hD).2.2.1)) hgrid
      obtain ⟨hF,hP⟩ := hY.pending p hp (fun h => hdis List.mem_cons_self h)
      obtain ⟨_,hv',hF',he⟩ := hf R Y hR hF hP
      have hstate := Sec4_RightReserveState.afterFinish hk (by omega) hG hn
        (fun _ h => hd h) hp hY hv' he hF'
      have hd' : p :: done ⊆ Sec4_recutCells G := by
        intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact hp
        exact hd h
      have hdis' : List.Disjoint ps (p :: done) := by
        intro q hh h
        rcases List.mem_cons.mp h with rfl|h
        · exact hnot hh
        exact hdis (List.mem_cons_of_mem _ hh) h
      obtain ⟨b,Hb,hb'⟩ := ih _ _ (fun _ h => hs (List.mem_cons_of_mem _ h)) hd' hnd hdis' hstate
      have haE := he.enlarge
        ((Sec4_spanLeft_le hG.1 hD).trans (hl.trans (hx.trans (Sec4_rightCursor_bounds (hn p hp)).1)))
        (hb.trans (hr.trans (Sec4_right_le_spanRight hG.1 hD)))
      have haP : Sec4_FinishPhase k t G R Y (Place_unused k t n p)
          (C * (Par.Lambda k : ℝ) * Sec4_reserveDistance k t p.1 p.2) a := by
        refine ⟨?_,hwid,hcost.trans (mul_le_mul_of_nonneg_left hq (by positivity)),hv',haE⟩
        intro u T hm
        obtain ⟨h₁,h₂,h₃,h₄,_,h₅⟩ := hc u T hm
        exact ⟨h₁,h₂,h₃,h₄,h₅⟩
      refine ⟨a ++ b,?_,?_⟩
      · rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
        exact haP.append Hb
      · rw [Sec4_runR_append,Sec4_compose_append_image,List.reverse_cons,List.append_assoc,
          List.singleton_append]
        exact hb'
  obtain ⟨s,hs,hd⟩ := loop (Sec4_recutCells G) [] X (fun _ h => h) (by simp)
    (Sec4_recutCells_nodup hG.1) (by simp) hX
  rw [Sec4_recutCells_distance] at hs
  exact ⟨s,hs,hd.placeReady (fun _ hp => by simpa using hp)⟩

end TwoThirds
