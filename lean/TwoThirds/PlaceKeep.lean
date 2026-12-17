import TwoThirds.PlaceOne
import TwoThirds.Sec4_Preservation

/-! ## Preservation between reassembled cells -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t j : ℕ} {X Y : Set TwoTorus} {D : Segment} {G : Input} {flip : Bool}
    {p q : Segment × ℕ} {ms : List Move}

theorem Place_transfer (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hD : D ∈ G)
    (hj : j < 2*D.n)
    (h : AgreeOn Y X (column (Sec4_recutLeft k t D j) (Sec4_recutLeft k t D (j+1)))) :
    (PlaceCell k J t D j flip X → PlaceCell k J t D j flip Y) ∧
    (PlaceDone k J t D j flip X → PlaceDone k J t D j flip Y) := by
  obtain ⟨h₁,h₂,hd,h₃,h₄⟩ := Place_geometry hk hG hD hj
  have hg := Sec4_g_pos k t
  have keep {a b : ℝ} {P : Set TwoTorus}
      (ha : Sec4_recutLeft k t D j ≤ a) (hb : b ≤ Sec4_recutLeft k t D (j+1))
      (hp : AgreeOn X P (column a b)) : AgreeOn Y P (column a b) := by
    apply Edge_agree_trans _ hp
    apply Edge_agree_mono h
    rintro z ⟨w,⟨l,r⟩,e⟩
    exact ⟨w,⟨ha.trans l,r.trans hb⟩,e⟩
  constructor
  · rintro ⟨hc,ha,hb,ho⟩
    exact ⟨keep (by linarith) (by linarith) hc, keep h₁ (by linarith) ha,
      keep (by linarith) h₄ hb, Edge_agree_trans (Edge_agree_mono h sdiff_subset) ho⟩
  · unfold PlaceDone
    rw [Place_finished]
    rintro ⟨hc,ho⟩
    exact ⟨keep (by linarith) (by linarith) hc, Edge_agree_trans (Edge_agree_mono h sdiff_subset) ho⟩

theorem Place_limits (hG : IsInput k t G) (hp : p ∈ Sec4_recutCells G) :
    Sec4_recutLeft k t p.1 p.2 ≤ 1 ∧ 0 ≤ Sec4_recutLeft k t p.1 (p.2+1) := by
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hx,hy⟩ := Place_bounds hG hd hj
  rw [Sec4_recutLeft_succ] at hy ⊢
  constructor <;> linarith [Sec4_rho_pos k t]

theorem Place_keep (hG : IsInput k t G) (hp : p ∈ Sec4_recutCells G)
    (hv : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (Sec4_recutLeft k t p.1 p.2) (Sec4_recutLeft k t p.1 (p.2+1)) 0 ms)
    (hq : q ∈ Sec4_recutCells G) (hne : q ≠ p) :
    AgreeOn (compose ms '' X) X (column (Sec4_recutLeft k t q.1 q.2)
      (Sec4_recutLeft k t q.1 (q.2+1))) := by
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hq
  obtain ⟨hx,hy⟩ := Place_bounds hG hd hj
  obtain ⟨hl,hr⟩ := Place_limits hG hp
  apply he.keepColumn hv hx hy hl hr (Sec4_recutCells_sep hG hq hp hne)
  · exact Last.ae_iff_agree.mp (Filter.Eventually.of_forall fun _ _ => Iff.rfl)
  · intro z; simp [up]

theorem Place_keepGaps (hG : IsInput k t G) (hp : p ∈ Sec4_recutCells G)
    (hv : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (Sec4_recutLeft k t p.1 p.2) (Sec4_recutLeft k t p.1 (p.2+1)) 0 ms)
    (h : Sec4_finishedGaps k J t G X) : Sec4_finishedGaps k J t G (compose ms '' X) := by
  intro r hr
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hl,hu⟩ := Place_limits hG hp
  obtain ⟨h₁,h₂⟩ := List.of_mem_zip hr
  have hx := (hG.2.1 _ h₁).2.1.trans (Sec4_segment_left_le_right k t _)
  have hy := (Sec4_segment_left_le_right k t _).trans (hG.2.1 _ (List.mem_of_mem_tail h₂)).2.2.1
  apply he.keepColumn hv hx hy hl hu _ (h r hr)
  · intro z; simp [up]
  · exact (Sec4_gap_separated hG.2.2 hd hr).symm.imp
      (fun h => h.trans (Sec4_recutLeft_bounds hj).1)
      (fun h => (Sec4_recutLeft_bounds hj).2.trans h)

end TwoThirds
