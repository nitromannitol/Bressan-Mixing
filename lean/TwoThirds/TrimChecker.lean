import TwoThirds.Sec4_CellPattern
import TwoThirds.Sec4_TrimLayout
import TwoThirds.LastCells

/-! ## Reading the checkerboard on a remaining run of cells -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus stripes column)

variable {k J t j : ℕ} {X : Set TwoTorus} {D : Segment} {flip : Bool}

theorem Trim_cell_cover {x : ℝ} (hl : D.left ≤ x) (hr : x < D.right k t) :
    ∃ j < D.n, Sec4_cellLeft k t D j ≤ x ∧ x < Sec4_cellLeft k t D j + Par.rho k t := by
  have h := Sec4_rho_pos k t
  let j := ⌊(x - D.left) / Par.rho k t⌋₊
  have hn := div_nonneg (sub_nonneg.mpr hl) h.le
  have hj : j < D.n := (Nat.floor_lt hn).mpr (by
    rw [div_lt_iff₀ h]
    unfold Segment.right at hr
    linarith)
  have h₁ := (le_div_iff₀ h).mp (Nat.floor_le hn)
  have h₂ := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one ((x - D.left) / Par.rho k t))
  refine ⟨j,hj,?_,?_⟩ <;> unfold Sec4_cellLeft j <;> linarith

theorem Sec4_CellPattern.subsegment {i n : ℕ} (hi : i % 2 = 0)
    (h : Sec4_CellPattern k J t D (i+j) flip X) :
    Sec4_CellPattern k J t (Sec4_subsegment k t D i n) j flip X := by
  have e : Sec4_cellLeft k t (Sec4_subsegment k t D i n) j = Sec4_cellLeft k t D (i+j) := by
    simp [Sec4_cellLeft, Sec4_subsegment]; ring
  have eo : Sec4_reserveFlip flip (i+j) = Sec4_reserveFlip flip j := by
    simp only [Sec4_reserveFlip, Nat.even_iff, Nat.add_mod i j 2, hi, zero_add, Nat.mod_mod]
  unfold Sec4_CellPattern at h ⊢
  rw [e]
  rw [eo] at h
  exact h

theorem Sec4_CellPattern.finished (h : Sec4_CellPattern k J t D j flip X) :
    AgreeOn X (Par.F k J) (finishedColumn k t D j) := by
  unfold finishedColumn
  have e : D.left + j * Par.rho k t + Par.rho k t / 2 - D.b j =
      Sec4_cellLeft k t D j + (Par.rho k t / 2 - D.b j) := by
    unfold Sec4_cellLeft; ring
  rw [e]
  exact h.2.2

theorem Sec4_CellPattern.ordinary (h : Sec4_CellPattern k J t D j flip X)
    (hb : 0 ≤ D.b j) (hj : j < D.n) :
    ∀ᵐ z : TwoTorus, z ∈ ordinaryPart k t D →
      Sec4_cellLeft k t D j ≤ rep z.1 → rep z.1 < Sec4_cellLeft k t D j + Par.rho k t →
      (z ∈ X ↔ z ∈ Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left)) := by
  have hp := Sec4_rho_pos k t
  filter_upwards [Last.ae_iff_agree.mpr h.1, Last.ae_iff_agree.mpr h.2.1] with z hL hR hz hl hr
  have hn : z ∉ finishedColumn k t D j := fun hm => hz.2 (mem_iUnion₂.mpr ⟨j, hj, hm⟩)
  have hs : rep z.1 < Sec4_cellLeft k t D j + (Par.rho k t / 2 - D.b j) ∨
      Sec4_cellLeft k t D j + Par.rho k t / 2 + D.b j < rep z.1 := by
    by_contra! h'
    apply hn
    unfold finishedColumn
    exact Last.inside (by unfold Sec4_cellLeft at h'; linarith [h'.1]) h'.2
  have hlo : (j : ℝ) ≤ (rep z.1 - D.left) / Par.rho k t := by
    rw [le_div_iff₀ hp]
    unfold Sec4_cellLeft at hl
    linarith
  have hhi : (rep z.1 - D.left) / Par.rho k t < (j : ℝ) + 1 := by
    rw [div_lt_iff₀ hp]
    unfold Sec4_cellLeft at hr
    linarith
  rcases hs with he | he
  · have hh : (rep z.1 - D.left) / Par.rho k t < (j : ℝ) + 1/2 := by
      rw [div_lt_iff₀ hp]
      unfold Sec4_cellLeft at he
      linarith
    refine (hL (Last.inside hl he.le)).trans (Iff.symm ?_)
    simpa using Sec4_checker_reserve (H := Par.H k t) (r := Par.rho k t) (α := D.left)
      (j := j) (i := j) (z := z) flip (Or.inl rfl) (by linarith) (by linarith)
  · have hh : (j : ℝ) + 1/2 < (rep z.1 - D.left) / Par.rho k t := by
      rw [lt_div_iff₀ hp]
      unfold Sec4_cellLeft at he
      linarith
    refine (hR (Last.inside he.le hr.le)).trans (Iff.symm ?_)
    simpa [Sec4_orient_not] using Sec4_checker_reserve (H := Par.H k t) (r := Par.rho k t)
      (α := D.left) (j := j) (i := j + 1) (z := z) flip (Or.inr rfl)
      (by push_cast; linarith) (by push_cast; linarith)

theorem Trim_agrees {G : Input} (hG : IsInput k t G)
    (hc : ∀ D ∈ G, ∀ j < D.n, Sec4_CellPattern k J t D j flip X)
    (hg : ∀ p ∈ G.zip G.tail, AgreeOn X (Par.F k J) (column (p.1.right k t) p.2.left)) :
    Agrees k J t G X := by
  refine ⟨fun D hD j hj => (hc D hD j hj).finished, hg, ?_⟩
  have e : ∀ D ∈ G, AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D) := by
    intro D hD
    obtain ⟨_,h₀,h₁,hb⟩ := hG.2.1 D hD
    have ha := ae_all_iff.mpr (fun j : Fin D.n =>
      (hc D hD j j.isLt).ordinary (hb j j.isLt).2.1 j.isLt)
    apply Last.ae_iff_agree.mp
    filter_upwards [ha, Last.interior h₀ h₁] with z hz hi ho
    obtain ⟨j,hj,hl,hr⟩ := Trim_cell_cover (hi ho.1).1.le (hi ho.1).2
    exact hz ⟨j,hj⟩ ho hl hr
  cases flip
  · exact .inl e
  · exact .inr e

end TwoThirds
