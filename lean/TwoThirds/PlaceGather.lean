import TwoThirds.PlaceReserve
import TwoThirds.Sec4_GroupProgram

/-! ## The gather phase after the right reserve suffixes have been finished -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def PlaceConstruction : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus} {flip : Bool},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G → Sec4_AfterMends k J t G flip X →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    ∃ ss, Sec4_FinishPhase k t G R X (Sec4_reservesWidth k t G)
      (C * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) ss ∧
      PlaceReady k J t G flip (compose (runR R ss X) '' X)

theorem Place_distance_nonneg {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G) :
    0 ≤ Sec4_reserveDistanceSum k t G := by
  rw [← Sec4_recutCells_distance]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  have hb := Sec4_group_halfWidths hG hd
  have h₁ := (Sec4_dHalf_bounds hb hj.le).2.1
  have h₂ := (Sec4_dHalf_bounds hb (by omega : p.2+1 ≤ 2*p.1.n)).2.1
  unfold Sec4_reserveDistance
  linarith [Sec4_g_pos k t]

theorem Place_gather (h : PlaceConstruction) : Sec4_GatherPhase := by
  obtain ⟨C,hC,k₀,H⟩ := h
  refine ⟨C+40,by positivity,max 5 k₀,?_⟩
  intro k J t G R X flip hk ht hG hX hR
  obtain ⟨s,hs,hp⟩ := H (by omega) ht hG hX hR
  obtain ⟨ms,hv,hc,he,ha⟩ := Place_reserve (by omega) hG hp
  have hr : runR R (s ++ Sec4_movesProgram ms) X = runR R s X ++ ms := by
    rw [Sec4_runR_append]
    have e := Sec4_runR_prepend R [] ms (compose (runR R s X) '' X)
    simp only [List.append_nil, runR] at e
    rw [e]
  refine ⟨s ++ Sec4_movesProgram ms, ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro u S hm
    apply hs.child
    exact (List.mem_append.mp hm).resolve_right (by simp [Sec4_movesProgram])
  · rw [List.map_append,List.sum_append,Sec4_movesProgram_width,add_zero,hs.width]
  · rw [List.map_append,List.sum_append,Sec4_movesProgram_cost]
    have hn := Place_distance_nonneg hG
    have hΛ := mul_le_mul_of_nonneg_right (Cost_one_le_Lambda k) hn
    linarith only [hs.own,hc,hΛ]
  · rw [hr]
    exact fun μ hm => (List.mem_append.mp hm).elim (hs.valid μ) (hv μ)
  · rw [hr]
    simpa only [add_zero] using hs.exterior.append he
  · rw [hr,Sec4_compose_append_image]
    exact ha

end TwoThirds
