import Bressan.TwoDirectionsStretchCount
import Bressan.TwoDirectionsStretchAverages

/-! # Integration of the portion bounds on a dyadic grid -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

theorem integrable_portionCount_grid {ε : ℝ} (hε : 0 < ε) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {a : ℕ} (hl : w.length = 2^a) {μ : Measure Pair} [IsFiniteMeasure μ] :
    Integrable (portionCount ε w) μ := by
  have hhit : Integrable (hitCount w) μ := by
    simp_rw [funext (hitCount_eq w)]
    exact integrable_finsetSum _ fun i _ => (integrable_const (1:ℝ)).indicator (measurableSet_hit w hw i)
  change Integrable (fun p => (1+hitCount w p) + ((completions ε w p).card:ℝ)) μ
  apply ((integrable_const (1:ℝ)).add hhit).add
  simp_rw [count_completions ε hε w hl]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    (integrable_const (1:ℝ)).indicator (measurableSet_charged ε w hw a j i)

theorem integrable_full_portionSum (ε : ℝ) (w : List StepMove)
    (hw : ∀ m ∈ w, m.Valid) {μ : Measure Pair} (hμ : Turns.MarginalsLe μ) :
    Integrable (fun p : Pair => portionSum ε w p.1 0 w.length) μ := by
  exact integrable_finsetSum _ fun i _ => (integral_traj_centered (ε:=ε) _ w hw i hμ).1

theorem scaleCount_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (scaleCount ε : ℝ) ≤ 1 + 2*Real.log (1/ε) := by
  have hL := Real.log_nonneg ((one_le_div hε).2 hε₁.le)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : 0 ≤ Real.logb 2 (1/ε) := div_nonneg hL hl2.le
  simp only [scaleCount,Nat.cast_add,Nat.cast_one]
  apply add_le_add le_rfl
  refine (Nat.floor_le hj).trans ?_
  apply (div_le_iff₀ hl2).2
  nlinarith [mul_nonneg hL (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

theorem absorb_portions {D m ρ σ K : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (hK : K = 4+D) :
    (m+2*ρ+220*σ)*(Real.log K+4/K-1) + 8/K*(D*σ) ≤ (m+2*ρ+220*σ)*Real.log K := by
  have hK' : 0 < K := by linarith
  set n := m+2*ρ+220*σ
  have hn : 8*σ-n ≤ 0 := by dsimp [n]; linarith
  have h : n*(Real.log K+4/K-1) + 8/K*(D*σ) = n*Real.log K + D/K*(8*σ-n) := by
    field_simp
    rw [hK]
    ring
  rw [h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hD hK'.le) hn)

end Bressan.TwoDirections.Stretch
