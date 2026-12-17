import TwoThirds.GroupEdgeSchedule
import TwoThirds.GroupEdgePattern

/-! The edge phase of a retained group, with the exact charged width and valid callbacks. -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupEdge_width (k t : ℕ) (G : Input) :
    ((GroupEdge_centers k t G).length : ℝ) * (6 * Par.w k t) = Sec4_edgesWidth k t G := by
  rw [GroupEdge_centers_length]
  induction G with
  | nil => simp [Sec4_edgesWidth]
  | cons D G ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Sec4_edgesWidth] at ih ⊢
    rw [add_mul, ih]

theorem GroupEdge_length_le (k t : ℕ) (G : Input) :
    ((GroupEdge_centers k t G).length : ℝ) ≤ ChargeCells G := by
  rw [GroupEdge_centers_length]
  induction G with
  | nil => simp [ChargeCells]
  | cons D G ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ChargeCells] at ih ⊢
    exact add_le_add (by exact_mod_cast (show D.n / 2 ≤ D.n by omega)) ih

/-- Lemma 3.1 applied to the ordered edge pairs of the group. -/
theorem Sec4_edges_phase (h31 : Sec4_lemma_3_1_strong) : Sec4_EdgesPhase := by
  obtain ⟨C, hC, k₀, hRun⟩ := GroupEdge_schedule h31
  refine ⟨C, hC, k₀, ?_⟩
  intro k J t G R X hk ht hG hX hR hRV
  let cs := GroupEdge_centers k t G
  obtain ⟨hF, hGap, hOrd⟩ := hX
  obtain ⟨flip, hOrd'⟩ : ∃ flip : Bool,
      ∀ D ∈ G, AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
        (ordinaryPart k t D) := by
    rcases hOrd with h | h
    · exact ⟨false, by simpa [Sec4_orient] using h⟩
    · exact ⟨true, by simpa [Sec4_orient] using h⟩
  have hReady (c : ℝ) (hc : c ∈ cs) : Sec4_edgeReady k t c X := by
    obtain ⟨D, hD, i, hi, rfl⟩ := GroupEdge_mem_centers.1 hc
    have h := GroupEdge_ready_pair hG hD hi (hOrd' D hD)
    cases flip
    · exact Or.inr h
    · exact Or.inl (by simpa [Sec4_orient] using h)
  obtain ⟨ss, hs, hread⟩ :=
    hRun hk ht hG hR hRV cs X (GroupEdge_centers_ordered hG)
      (fun _ hc => GroupEdge_center_bounds hG hc) hReady
  have hW : ((cs.length : ℝ) * (6 * Par.w k t)) = Sec4_edgesWidth k t G := GroupEdge_width k t G
  rw [hW] at hs
  refine ⟨ss, flip, ⟨hs.child, hs.width, hs.own.trans ?_, hs.valid, hs.exterior⟩,
    GroupEdge_after ht hG hF hGap hOrd' hread⟩
  have hB : 0 ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg hC.le (Sec4_w_pos k t).le) (by positivity)
  calc
    C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 * cs.length ≤
        C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 * ChargeCells G :=
      mul_le_mul_of_nonneg_left (GroupEdge_length_le k t G) hB
    _ = _ := by ring

end TwoThirds
