import TwoThirds.PlaceData
import TwoThirds.TrimChecker

/-! ## Reading the next input after both reserves have been placed -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t j : ℕ} {G : Input} {D : Segment} {X : Set TwoTorus} {flip : Bool}

def PlaceDone (k J t : ℕ) (D : Segment) (j : ℕ) (flip : Bool) (X : Set TwoTorus) : Prop :=
  let F := finishedColumn k (t+1) (Sec4_nextSegment k t D) j
  let cell := column (Sec4_recutLeft k t D j) (Sec4_recutLeft k t D (j+1))
  AgreeOn X (Par.F k J) F ∧
    AgreeOn X (Sec4_orient flip (checker (Par.H k t / 2) (Par.rho k t / 2) D.left)) (cell \ F)

theorem Place_finished (k t : ℕ) (D : Segment) (j : ℕ) :
    finishedColumn k (t+1) (Sec4_nextSegment k t D) j =
      column (Sec4_recutCenter k t D j - (dHalf (Par.w k t) D.n D.b (j+1) + Par.g k t))
        (Sec4_recutCenter k t D j + (dHalf (Par.w k t) D.n D.b (j+1) + Par.g k t)) := by
  simp only [finishedColumn, Sec4_nextSegment, Sec4_rho_succ, Sec4_recutCenter]
  congr 1 <;> ring

theorem Place_left (k t : ℕ) (D : Segment) (j : ℕ) :
    Sec4_cellLeft k (t+1) (Sec4_nextSegment k t D) j = Sec4_recutLeft k t D j := by
  simp only [Sec4_cellLeft, Sec4_nextSegment, Sec4_rho_succ, Sec4_recutLeft]

theorem Place_gaps (h : Sec4_finishedGaps k J t G X) :
    Sec4_finishedGaps k J (t+1) (Sec4_nextGroup k t G) X := by
  intro p hp
  rw [Sec4_nextGroup, ← List.map_tail, List.zip_map_left, List.zip_map_right] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hq
  change AgreeOn X _ (column ((Sec4_nextSegment k t a).right k (t+1)) b.left)
  rw [Sec4_nextSegment_right]
  exact h _ hab

theorem Place_agrees (hG : Sec4_GroupInput k t G) (hg : Sec4_finishedGaps k J t G X)
    (hc : ∀ D ∈ G, ∀ j < 2 * D.n, PlaceDone k J t D j flip X) :
    Agrees k J (t+1) (Sec4_nextGroup k t G) X := by
  refine ⟨?_, Place_gaps hg, ?_⟩
  · intro E hE j hj
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hE
    exact (hc D hD j hj).1
  have h : ∀ E ∈ Sec4_nextGroup k t G, AgreeOn X
      (Sec4_orient flip (checker (Par.H k (t+1)) (Par.rho k (t+1)) E.left))
      (ordinaryPart k (t+1) E) := by
    intro E hE
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hE
    have hr := (hG.1.2.1 D hD).2.2.1
    rw [← Sec4_nextSegment_right k t D] at hr
    have ha := ae_all_iff.mpr fun j : Fin (2 * D.n) => Last.ae_iff_agree.mpr (hc D hD j j.isLt).2
    rw [Sec4_H_succ, Sec4_rho_succ]
    apply Last.ae_iff_agree.mp
    filter_upwards [ha, Last.interior (show 0 ≤ (Sec4_nextSegment k t D).left from
      (hG.1.2.1 D hD).2.1) hr] with z hz hi ho
    obtain ⟨j,hj,hl,hu⟩ := Trim_cell_cover (hi ho.1).1.le (hi ho.1).2
    rw [Place_left] at hl hu
    rw [Sec4_rho_succ] at hu
    apply hz ⟨j,hj⟩
    refine ⟨⟨rep z.1, ⟨hl, ?_⟩, coe_rep _⟩, fun hf => ho.2 (mem_iUnion₂.mpr ⟨j,hj,hf⟩)⟩
    rw [Sec4_recutLeft_succ]; exact hu.le
  cases flip
  · exact .inl (by simpa [Sec4_orient] using h)
  · exact .inr (by simpa [Sec4_orient] using h)

end TwoThirds
