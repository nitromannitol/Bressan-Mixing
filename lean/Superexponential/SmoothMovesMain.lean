import Superexponential.SmoothMovesShift

/-!
# Smooth realization of sequences of moves

Every valid move is realized by a smooth incompressible flow up to an exceptional set of small area
(`realizes_move`); running the flows one after the other realizes any finite sequence of valid moves
(`realizes_compose`). This proves the step `SmoothRealization` of the proof of Theorem 1.2.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.SmoothMoves

/-- A valid move is realized at cost at most `384 π` times its cost. -/
theorem realizes_move {m : Move} (hm : m.Valid) {η : ℝ} (hη : 0 < η) :
    Realizes m.map η ((384 * Real.pi) * m.cost) := by
  cases m with
  | shift α β s =>
    exact (realizes_shift hm.1 hm.2 hη).mono le_rfl (by
      change 2 * |s| ≤ (384 * Real.pi) * (2 * |s|)
      nlinarith [Real.pi_gt_three, abs_nonneg s])
  | turn a₁ a₂ ℓ ccw => exact realizes_turn ccw hm.1 hm.2 hη

/-- A finite sequence of valid moves is realized at cost at most `384 π` times its total cost. -/
theorem realizes_compose : ∀ (ms : List Move), (∀ m ∈ ms, m.Valid) → ∀ η : ℝ, 0 < η →
    Realizes (compose ms) η ((384 * Real.pi) * totalCost ms)
  | [], _, η, hη => by
    exact (realizes_id η hη.le).mono le_rfl (by simp [totalCost])
  | m :: ms, h, η, hη => by
    have H₁ := realizes_move (h m List.mem_cons_self) (half_pos hη)
    have H₂ := realizes_compose ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
      (η / 2) (half_pos hη)
    refine (H₁.comp H₂).mono (by linarith) (by simp only [totalCost, List.map_cons, List.sum_cons]; linarith)
      |>.congr ?_
    rfl

end Superexponential.SmoothMoves

namespace Superexponential

open SmoothMoves

/-- Step `SmoothRealization` of the proof of Theorem 1.2. -/
theorem smoothRealization : SmoothRealization := by
  refine ⟨384 * Real.pi, by positivity, fun ms hms η hη => ?_⟩
  obtain ⟨X, Φ, G, hΦ, hp, hG, hf, hc⟩ := realizes_compose ms hms η hη
  exact ⟨X, Φ, G, fun t _ p => by
    exact (Superexponential.IncompressibleFlow.divergence_free X) t ‹_› p, hΦ, hp, hG, hf, hc⟩

end Superexponential
