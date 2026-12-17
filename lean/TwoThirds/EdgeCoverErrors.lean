import TwoThirds.EdgeCoverGeometry
import TwoThirds.EdgeStep2Regions

/-! # The exact bands where Step 2 can leave a wrong ordinary tile -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

def Edge_tailD (k t i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if i < n then Edge_tailD k t i n + edgeD k t (n + 1) else 0

theorem Edge_bad_right_round {k t n : ℕ} {κ θ : ℝ} {z : TwoTorus}
    (h : ¬ Edge_okR k t κ n (up θ z)) :
    ∃ i < n, ∃ j < 11 + k,
      up (θ + Edge_tailD k t i n + edgeP k t (i + 1)) z ∈
        Edge_errR (κ + 2 * Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1))
          (2 ^ (11 + k)) (EdgeCover.periods k t i) j (11 + k) := by
  induction n generalizing θ with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [Edge_okR_succ, not_and_or] at h
    rcases h with h | h
    · rw [Edge_up_add] at h
      obtain ⟨i, hi, j, hj, hz⟩ := ih h
      refine ⟨i, by omega, j, hj, ?_⟩
      simpa only [Edge_tailD, if_pos hi, add_left_comm, add_assoc, add_comm] using hz
    · push_neg at h
      obtain ⟨j, hj, h⟩ := h
      refine ⟨n, by omega, j, hj, ?_⟩
      rw [Edge_up_add] at h
      simpa [Edge_tailD, EdgeCover.periods] using h

theorem Edge_right_error_bands {k t i j : ℕ} {κ θ : ℝ} {z : TwoTorus}
    (hi : i < k - 2)
    (hz : up (θ + edgeP k t (i + 1)) z ∈ Edge_errR (κ + 2 * Par.w k t)
      (edgeP k t (i + 1)) (edgeP k t (i + 1)) (2 ^ (11 + k))
      (EdgeCover.periods k t i) j (11 + k)) :
    let p := edgeP k t (i + 1)
    let D := edgeD k t (i + 1)
    let x := κ + 2 * Par.w k t
    let n := EdgeCover.periods k t i * 2 ^ j
    z ∈ Edge_bands x (p / 2 ^ (j + 1)) (-θ) p (D / 2 ^ j) n ∨
      z ∈ Edge_bands x (p / 2 ^ (j + 1)) (-θ - D / 2 ^ j) p (D / 2 ^ j) n := by
  have hD := (Edge_round_facts k t i (by omega)).2.2.2.1
  have same (n : ℕ) : (2 : ℝ) ^ (11 + k) * (edgeP k t (i + 1) / 2 ^ n) =
      edgeD k t (i + 1) / 2 ^ n := by rw [hD, mul_div_assoc]
  have hcancel : (2 : ℝ) ^ (11 + k) * (edgeP k t (i + 1) / 2 ^ (11 + k)) =
      edgeP k t (i + 1) := by field_simp
  unfold Edge_errR at hz
  rw [hcancel, same j] at hz
  rcases hz with h | h
  · left
    convert Edge_up_bands h using 2 <;> ring
  · right
    convert Edge_up_bands h using 2 <;> ring

theorem Edge_left_error_bands {k t i j : ℕ} {κ : ℝ} {z : TwoTorus}
    (hi : i < k - 2)
    (hz : z ∈ Edge_errL (κ - Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1))
      (2 ^ (11 + k)) (EdgeCover.periods k t i) j) :
    let p := edgeP k t (i + 1)
    let D := edgeD k t (i + 1)
    let x := κ - Par.w k t
    let n := EdgeCover.periods k t i * 2 ^ j
    z ∈ Edge_bands (x - p / 2 ^ j) (p / 2 ^ (j + 1)) 0 p (D / 2 ^ j) n ∨
      z ∈ Edge_bands (x - p / 2 ^ (j + 1)) (p / 2 ^ (j + 1)) (D / 2 ^ (j + 1)) p (D / 2 ^ j) n := by
  have hD := (Edge_round_facts k t i (by omega)).2.2.2.1
  have same (n : ℕ) : (2 : ℝ) ^ (11 + k) * (edgeP k t (i + 1) / 2 ^ n) =
      edgeD k t (i + 1) / 2 ^ n := by rw [hD, mul_div_assoc]
  unfold Edge_errL at hz
  rwa [same j, same (j + 1)] at hz

/-- The repeated vertical periods are integers when expressed in fine rows. -/
theorem Edge_phase_period_grid {k i t j : ℕ} (hi : i < k - 2) (hj : j ≤ 11 + k + EdgeCover.P k i) :
    ((2 ^ (11 + k + EdgeCover.P k i - j) : ℕ) : ℝ) * (Par.e k t / 2) =
      edgeD k t (i + 1) / 2 ^ j := by
  rw [(Edge_round_facts k t i (by omega)).2.2.2.1, ← EdgeCover.P_tile k t i]
  push_cast
  rw [← mul_assoc, ← pow_add]
  nth_rw 2 [← Nat.sub_add_cancel hj]
  rw [pow_add]
  field_simp

theorem Edge_tailD_grid (k t : ℕ) {i n : ℕ} (hn : n ≤ k - 2) :
    Edge_onGrid (Par.e k t / 2) (Edge_tailD k t i n) := by
  induction n with
  | zero => exact ⟨0, by simp [Edge_tailD]⟩
  | succ n ih =>
    rw [Edge_tailD]
    split
    · apply Edge_onGrid_add (ih (by omega))
      have h := Edge_phase_period_grid (k := k) (t := t) (i := n) (j := 0) (by omega) (by omega)
      refine ⟨2 ^ (11 + k + EdgeCover.P k n), ?_⟩
      push_cast at h ⊢
      simpa using h.symm
    · exact ⟨0, by simp⟩

end TwoThirds
