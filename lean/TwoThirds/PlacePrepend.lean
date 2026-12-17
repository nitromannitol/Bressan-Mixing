import TwoThirds.PlaceGather

/-! ## Charging the preliminary displacement before the compression calls -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

theorem Place_prepend {k t : ℕ} {G : Input} {X : Set TwoTorus}
    {R : ℕ → Input → Set TwoTorus → List Move} {C B : ℝ} {ms : List Move} {s : List RStep}
    (hG : Sec4_GroupInput k t G)
    (hv : ∀ μ ∈ ms, μ.Valid) (hc : totalCost ms ≤ 80 * Sec4_reserveDistanceSum k t G)
    (he : Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms)
    (h : Sec4_FinishPhase k t G R (compose ms '' X) B
      (C * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) s) :
    Sec4_FinishPhase k t G R X B
      ((80 + C) * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G)
      (Sec4_movesProgram ms ++ s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u S hm
    exact h.child u S ((List.mem_append.mp hm).resolve_left (by simp [Sec4_movesProgram]))
  · rw [List.map_append,List.sum_append,Sec4_movesProgram_width,zero_add,h.width]
  · have hn := Place_distance_nonneg hG
    rw [List.map_append,List.sum_append,Sec4_movesProgram_cost]
    linarith only [mul_le_mul_of_nonneg_right (Cost_one_le_Lambda k) hn,hc,h.own]
  · rw [Sec4_runR_prepend]
    exact fun μ hm => (List.mem_append.mp hm).elim (hv μ) (h.valid μ)
  · rw [Sec4_runR_prepend]
    simpa only [zero_add] using he.append h.exterior

end TwoThirds
