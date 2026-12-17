import TwoThirds.PlaceGather
import TwoThirds.PlaceSuffix
import TwoThirds.Assembly

/-! ## Combining the two reserve budgets, the compression phase and final exchanges -/

noncomputable section
namespace TwoThirds

theorem Place_account (k t : ℕ) (G : Input) (n : Segment × ℕ → ℕ) :
    Sec4_reservesWidth k t G / 2 +
      ((Sec4_recutCells G).map (fun p => (n p : ℝ) * (2 * Par.w k t))).sum +
      ((Sec4_recutCells G).map (Place_unused k t n)).sum = Sec4_reservesWidth k t G := by
  have h (ps : List (Segment × ℕ)) :
      (ps.map (fun p => (n p : ℝ) * (2 * Par.w k t))).sum +
      (ps.map (Place_unused k t n)).sum = (ps.map fun _ => Par.g k t).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [add_add_add_comm,ih,Place_unused]
      ring
  rw [add_assoc,h,Sec4_recutCells_width]
  ring

theorem Place_collect (h : PlaceCompression) : PlaceConstruction := by
  obtain ⟨A,hA,prep⟩ := Sec4_prepareAll lemma_2_1
  obtain ⟨B,hB,k₀,compress⟩ := h
  obtain ⟨C,hC,finish⟩ := Place_suffix
  refine ⟨A+B+C,by positivity,max 5 k₀,?_⟩
  intro k J t G R X flip hk ht hG hX hR
  obtain ⟨a,ha,_,hp⟩ := prep (by omega) ht hG hX hR
  obtain ⟨n,b,hn,hb,hq⟩ := compress (by omega) ht hG hp hR
  obtain ⟨c,hc,hr⟩ := finish (by omega) ht hG hn hq hR
  have hrun : compose (runR R (a ++ b) X) '' X =
      compose (runR R b (compose (runR R a X) '' X)) '' (compose (runR R a X) '' X) := by
    rw [Sec4_runR_append,Sec4_compose_append_image]
  rw [← hrun] at hc hr
  have he := (ha.append hb).append hc
  rw [Place_account] at he
  refine ⟨(a ++ b) ++ c, ?_, ?_⟩
  · convert he using 1
    ring
  · rw [Sec4_runR_append,Sec4_compose_append_image]
    exact hr

theorem gather_of_compression (h : PlaceCompression) : Sec4_GatherPhase :=
  Place_gather (Place_collect h)

end TwoThirds
