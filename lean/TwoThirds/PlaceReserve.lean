import TwoThirds.PlaceKeep

/-! ## Running the final exchanges over the complete list of recut cells -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}

theorem Place_run (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (ps : List (Segment × ℕ)) (hn : ps.Nodup) (hs : ps ⊆ Sec4_recutCells G)
    (hg : Sec4_finishedGaps k J t G X)
    (hi : ∀ p ∈ ps, PlaceCell k J t p.1 p.2 flip X)
    (ho : ∀ p ∈ Sec4_recutCells G, p ∉ ps → PlaceDone k J t p.1 p.2 flip X) :
    ∃ ms, (∀ μ ∈ ms, μ.Valid) ∧
      totalCost ms ≤ 40 * (ps.map fun p => Sec4_reserveDistance k t p.1 p.2).sum ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      Agrees k J (t+1) (Sec4_nextGroup k t G) (compose ms '' X) := by
  induction ps generalizing X with
  | nil =>
    obtain ⟨hl,_,hr⟩ := Sec4_span_bounds hG.1
    refine ⟨[],by simp,by simp [totalCost],Sec4_Exterior.of_fix hl hr (fun _ _ => rfl),?_⟩
    have hx : compose [] '' X = X := Set.image_id _
    rw [hx]
    exact Place_agrees hG hg fun D hD j hj =>
      ho (D,j) (Sec4_mem_recutCells.mpr ⟨hD,hj⟩) (by simp)
  | cons p ps ih =>
    obtain ⟨hnp,hn⟩ := List.nodup_cons.mp hn
    have hp : p ∈ Sec4_recutCells G := hs List.mem_cons_self
    obtain ⟨hD,hj⟩ := Sec4_mem_recutCells.mp hp
    obtain ⟨ms,hv,hc,he,hd⟩ := Place_one hk hG hD hj (hi p (by simp))
    have hs' : ps ⊆ Sec4_recutCells G := fun _ h => hs (List.mem_cons_of_mem _ h)
    have keep (q) (hq : q ∈ Sec4_recutCells G) (hne : q ≠ p) :=
      Place_transfer (J := J) (flip := flip) hk hG (Sec4_mem_recutCells.mp hq).1
        (Sec4_mem_recutCells.mp hq).2 (Place_keep (X := X) hG.1 hp hv he hq hne)
    obtain ⟨ns,nv,nc,ne,nh⟩ := ih hn hs' (Place_keepGaps hG.1 hp hv he hg)
      (fun q hq => (keep q (hs' hq) (by rintro rfl; contradiction)).1
        (hi q (List.mem_cons_of_mem _ hq)))
      (fun q hq hl => by
        by_cases h : q = p
        · subst q; exact hd
        exact (keep q hq h).2 (ho q hq (by simp [h,hl])))
    refine ⟨ms ++ ns, fun μ hm => (List.mem_append.mp hm).elim (hv μ) (nv μ), ?_, ?_, ?_⟩
    · rw [Sec4_totalCost_append, List.map_cons, List.sum_cons, mul_add]
      exact add_le_add hc nc
    · obtain ⟨hl,hr⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
      have he' := he.enlarge ((Sec4_spanLeft_le hG.1 hD).trans hl)
        (hr.trans (Sec4_right_le_spanRight hG.1 hD))
      simpa only [add_zero] using he'.append ne
    · rw [Sec4_compose_append_image]
      exact nh

/-- The two placements cost at most forty times the sum of reserve distances.
Their exterior displacement is zero, and the recut group has its prescribed colors. -/
theorem Place_reserve (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (h : PlaceReady k J t G flip X) :
    ∃ ms, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 40 * Sec4_reserveDistanceSum k t G ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      Agrees k J (t+1) (Sec4_nextGroup k t G) (compose ms '' X) := by
  rw [← Sec4_recutCells_distance]
  exact Place_run (flip := flip) hk hG _ (Sec4_recutCells_nodup hG.1) (fun _ h => h) h.1
    (fun p hp => h.2 _ (Sec4_mem_recutCells.mp hp).1 _ (Sec4_mem_recutCells.mp hp).2)
    (fun _ hp hn => (hn hp).elim)

end TwoThirds
