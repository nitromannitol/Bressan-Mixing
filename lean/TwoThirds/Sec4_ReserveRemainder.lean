import TwoThirds.Sec4_FinishCell
import TwoThirds.Sec4_GatherGeometry

/-!
# Finishing the unspent right reserve

Two neighboring compression calls leave a positive aligned suffix. The finish
uses that suffix as an actual child, preserves the finished prefix, and moves
the region on its right down by a whole number of periods.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem Sec4_finishReserveRemainder :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {x : ℝ} {n : ℕ},
      2 ≤ k → n ≤ 4 * Par.Lambda k → 0 ≤ x → x + Par.g k t ≤ 1 →
      Sec4_Mul (Par.rho k (t + Par.Q k)) x →
      let p := x + n * (2 * Par.w k t)
      let B := Par.g k t - n * (2 * Par.w k t)
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ u T, RStep.call u T ∈ ss → u = t + Par.Q k ∧ IsInput k u T ∧
          Sec4_Aligned k u T ∧ T.length = 1 ∧
          (∀ D ∈ T, ∀ j < D.n, D.b j = 0) ∧ Par.e k t ≤ activeWidth k u T) ∧
        (ss.map (RStep.width k)).sum = B ∧
        (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) * Par.g k t ∧
        ∀ R X, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          AgreeOn X (Par.F k J) (column x p) →
          AgreeOn X (stripes (Par.e k t)) (column p (x + Par.g k t)) →
          Sec4_callsAgree k J R ss X ∧ (∀ μ ∈ runR R ss X, μ.Valid) ∧
          AgreeOn (compose (runR R ss X) '' X) (Par.F k J) (column x (x + Par.g k t)) ∧
          Sec4_Exterior p (x + Par.g k t) (Par.V k * B / 2) (runR R ss X) := by
  obtain ⟨C, hC, hfin⟩ := Sec4_finishPrepared
  refine ⟨C, hC, ?_⟩
  intro k J t x n hk hn hx hy hA p B
  have hw := Sec4_w_pos k t
  have hg := Sec4_g_lower k t
  have hΛ := Cost_one_le_Lambda k
  have hΛw := mul_le_mul_of_nonneg_right hΛ hw.le
  have hn' : (n : ℝ) ≤ 4 * Par.Lambda k := by exact_mod_cast hn
  have hused := mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ 2 * Par.w k t)
  have hnn : 0 ≤ (n : ℝ) * (2 * Par.w k t) := by positivity
  have hB : 0 < B := by dsimp [B]; nlinarith only [hused, hg, hw, hΛw]
  have hBg : B ≤ Par.g k t := by dsimp [B]; linarith
  have hxp : x ≤ p := le_add_of_nonneg_right hnn
  have hpy : p + B = x + Par.g k t := by dsimp [p, B]; ring
  have hpy' : p ≤ x + Par.g k t := by linarith
  have heg := (Sec4_half_w_mul_e k t).trans (Sec4_g_mul_half_w k t)
  have heρ : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
    (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from ⟨2, by simp⟩).trans
      (Sec4_rhoQ_e k t)
  have heused := (Sec4_compression_use_grid k t n).1
  obtain ⟨m, T, hm, hmC, hT, hTa, hTL, hTb, hTW, hTmin, _, _, _, hp⟩ :=
    hfin (J := J) hk hB (hx.trans hxp) (hpy ▸ hy) (heg.sub heused) (hA.add (heρ.trans heused))
  refine ⟨Sec4_movesProgram m ++ [.call (t + Par.Q k) T], ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hm μ (Sec4_move_mem_program (by simpa using hμ))
  · intro u S hS
    have h : u = t + Par.Q k ∧ S = T := by simpa [Sec4_movesProgram] using hS
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hT, hTa, hTL, hTb, by rwa [hTW]⟩
  · simp [RStep.width, Sec4_movesProgram_width, hTW]
  · simp only [List.map_append, List.sum_append, Sec4_movesProgram_cost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Sec4_stepCost, add_zero]
    exact hmC.trans (mul_le_mul_of_nonneg_left hBg (mul_nonneg hC.le (Nat.cast_nonneg _)))
  · intro R X hR hpref hsuf
    rw [← hpy] at hsuf
    obtain ⟨hcall, hvalid, hF, he⟩ := hp R X hR hsuf
    rw [hpy] at he hF
    refine ⟨hcall, hvalid, ?_, he⟩
    have hpre := he.agreeLeft hvalid hx le_rfl (hpy'.trans hy) hpref
    have h := Sec4_agree_union hpre hF
    rwa [Sec4_column_join hxp hpy'] at h

end TwoThirds
