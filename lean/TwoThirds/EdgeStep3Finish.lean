import TwoThirds.EdgeStep3Arms
import TwoThirds.EdgeCallGrid
import TwoThirds.SlideAeBijProof
import TwoThirds.Lemma22

/-! # Finishing a prepared arm in Step 3 -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- Finishing one arm uses one child of active width `w`. The other arm and the
already-finished core lie on one side of the finish, where its effect is known. -/
theorem Edge_finish_arm (h23 : lemma_2_3_statement) :
    ∃ C > (0 : ℝ), ∀ k J t : ℕ, 2 ≤ k → ∀ x : ℝ, 0 ≤ x → x + Par.w k t ≤ 1 →
    ∃ (ms : List Move) (nc : ℕ),
      (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ C * (Par.Lambda k : ℝ) * Par.w k t ∧
      IsInput k (t + Par.Q k) [bareSegment x nc] ∧
      activeWidth k (t + Par.Q k) [bareSegment x nc] = Par.w k t ∧
      (∀ z, z ∉ column x (x + Par.w k t) → compose ms z = z) ∧
      ∀ R, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
        AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.w k t)) →
        (∀ μ ∈ Edge_fin R ms x nc Y, μ.Valid) ∧
        AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) (Par.F k J) (column x (x + Par.w k t)) ∧
        (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose (Edge_fin R ms x nc Y) z = z) ∧
        (∀ z : TwoTorus, x + Par.w k t < rep z.1 →
          compose (Edge_fin R ms x nc Y) z = down (Par.H k t / 2) z) ∧
        AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < x} ∧
        AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
          {z | x + Par.w k t < rep z.1} := by
  obtain ⟨C, hC, finish⟩ := Edge_parts_half slideAeBij_holds h23 lemma_2_2_a
  refine ⟨C, hC, fun k J t hk x hx hxw => ?_⟩
  let n : ℕ := 2 ^ (144 + 6 * k)
  have width : Par.e k t * (n : ℝ) = Par.w k t := Edge_arm_width_eq k t
  have shift : Par.V k * Par.w k t / 2 = Par.H k t / 2 := by
    rw [Edge_V_eq, Edge_H_eq, Edge_rho_eq]
    ring
  obtain ⟨ms, nc, hv, hc, hfix, hinput, hwidth, hrun⟩ :=
    finish k J t x n hk (by dsimp [n]; exact Nat.one_le_two_pow) hx (by rw [width]; exact hxw)
  rw [width] at hc hfix hwidth hrun
  rw [shift] at hrun
  refine ⟨ms, nc, (fun μ hμ => (hv μ hμ).2), hc.trans ?_, hinput, hwidth, hfix, hrun⟩
  apply mul_le_mul_of_nonneg_right _ (Edge_w_pos k t).le
  apply mul_le_mul_of_nonneg_left _ hC.le
  simp only [Par.Lambda, Nat.cast_add, Nat.cast_ofNat]
  linarith

end TwoThirds
