import TwoThirds.GroupEdgeGeometry
import TwoThirds.GroupMendPattern

/-! In the initial pattern the two windows of each edge pair have opposite colors. -/

noncomputable section

open Set Filter MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem GroupEdge_window {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj0 : 1 ≤ j) (hj1 : j < D.n) {z : TwoTorus}
    (hz0 : 0 < rep z.1)
    (hz : z ∈ column (D.left + (j : ℝ) * Par.rho k t - Par.rho k t / 4)
      (D.left + (j : ℝ) * Par.rho k t + Par.rho k t / 4)) :
    z ∈ ordinaryPart k t D ∧
      D.left + (j : ℝ) * Par.rho k t - Par.rho k t / 4 ≤ rep z.1 ∧
      rep z.1 ≤ D.left + (j : ℝ) * Par.rho k t + Par.rho k t / 4 := by
  let ρ := Par.rho k t
  have hρ : 0 < ρ := Sec4_rho_pos k t
  obtain ⟨_, hDL, hDR, hB⟩ := hG.2.1 D hD
  have hDj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hDj1 : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj1
  have hleft : D.left ≤ D.left + (j : ℝ) * ρ - ρ / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hDj0 hρ.le]
  have hright : D.left + (j : ℝ) * ρ + ρ / 4 ≤ D.right k t := by
    change _ ≤ D.left + (D.n : ℝ) * ρ
    nlinarith [mul_le_mul_of_nonneg_right hDj1 hρ.le]
  have ⟨hzL, hzR⟩ := GroupMend_mem_column_bounds (hDL.trans hleft) (hright.trans hDR) hz hz0
  change D.left + (j : ℝ) * ρ - ρ / 4 ≤ rep z.1 at hzL
  change rep z.1 ≤ D.left + (j : ℝ) * ρ + ρ / 4 at hzR
  refine ⟨⟨⟨rep z.1, ⟨hleft.trans hzL, hzR.trans hright⟩, coe_rep _⟩, ?_⟩, hzL, hzR⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  obtain ⟨hi', hiZ⟩ := mem_iUnion.1 hi
  have hbi := (hB i hi').2.2
  change D.b i ≤ ρ / 16 at hbi
  have hI0 : D.left ≤ D.left + (i : ℝ) * ρ + ρ / 2 - D.b i := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hρ.le]
  have hI1 : D.left + (i : ℝ) * ρ + ρ / 2 + D.b i ≤ D.right k t := by
    have hiR : (i : ℝ) + 1 ≤ D.n := by exact_mod_cast hi'
    change _ ≤ D.left + (D.n : ℝ) * ρ
    nlinarith [mul_le_mul_of_nonneg_right hiR hρ.le]
  have ⟨hp0, hp1⟩ := GroupMend_mem_column_bounds (hDL.trans hI0) (hI1.trans hDR) hiZ hz0
  change D.left + (i : ℝ) * ρ + ρ / 2 - D.b i ≤ rep z.1 at hp0
  change rep z.1 ≤ D.left + (i : ℝ) * ρ + ρ / 2 + D.b i at hp1
  by_cases hij : i < j
  · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith [mul_le_mul_of_nonneg_right hij' hρ.le]
  · have hij' : (j : ℝ) ≤ i := by exact_mod_cast le_of_not_gt hij
    nlinarith [mul_le_mul_of_nonneg_right hij' hρ.le]

theorem GroupEdge_ready_window {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj0 : 1 ≤ j) (hj1 : j < D.n)
    {flip : Bool} {X : Set TwoTorus}
    (hX : AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D)) :
    AgreeOn X (Sec4_orient flip (if Even j then stripes (Par.H k t) else (stripes (Par.H k t))ᶜ))
      (column (D.left + (j : ℝ) * Par.rho k t - Par.rho k t / 4)
        (D.left + (j : ℝ) * Par.rho k t + Par.rho k t / 4)) := by
  apply GroupMend_ae_agree
  filter_upwards [GroupMend_gridFree_ae 0 0, GroupMend_agree_ae hX] with z hz0 he hz
  obtain ⟨ho, hl, hr⟩ := GroupEdge_window hG hD hj0 hj1 (GroupMend_grid_pos hz0.1) hz
  refine (he ho).trans (GroupMend_orient_iff flip ?_)
  have hc := GroupEdge_checker_strip (H := Par.H k t) (j := j) (Sec4_rho_pos k t) hl hr
  by_cases hj : Even j <;> simpa [hj] using hc

theorem GroupEdge_ready_pair {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {i : ℕ} (hi : i < D.n / 2)
    {flip : Bool} {X : Set TwoTorus}
    (hX : AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D)) :
    let c := Sec4_edgeCenter k t D i
    let ρ := Par.rho k t
    let P := Sec4_orient flip (stripes (Par.H k t))
    AgreeOn X Pᶜ (column (c - ρ / 4) (c + ρ / 4)) ∧
      AgreeOn X P (column (c + ρ - ρ / 4) (c + ρ + ρ / 4)) := by
  obtain ⟨m, hm⟩ := (hG.2.2.1 D hD).1
  have h0 := GroupEdge_ready_window hG.1 hD (j := 2 * i + 1) (by omega) (by omega) hX
  have h1 := GroupEdge_ready_window hG.1 hD (j := 2 * i + 2) (by omega) (by omega) hX
  have he0 : ¬Even (2 * i + 1) := by rw [Nat.even_iff]; omega
  have he1 : Even (2 * i + 2) := by rw [Nat.even_iff]; omega
  rw [if_neg he0] at h0
  rw [if_pos he1] at h1
  let c := Sec4_edgeCenter k t D i
  let ρ := Par.rho k t
  have e0 : D.left + ((2 * i + 1 : ℕ) : ℝ) * ρ = c := by
    dsimp [c, Sec4_edgeCenter, ρ]
    push_cast
    ring
  have e1 : D.left + ((2 * i + 2 : ℕ) : ℝ) * ρ = c + ρ := by
    dsimp [c, Sec4_edgeCenter, ρ]
    push_cast
    ring
  change AgreeOn X _ (column (c - ρ / 4) (c + ρ / 4)) ∧ _
  constructor
  · rw [← e0]
    cases flip <;> simpa [Sec4_orient, ρ] using h0
  · change AgreeOn X _ (column (c + ρ - ρ / 4) (c + ρ + ρ / 4))
    rw [← e1]
    exact h1

end TwoThirds
