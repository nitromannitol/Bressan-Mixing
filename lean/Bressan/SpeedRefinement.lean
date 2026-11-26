import Bressan.SpeedRefinementIdentity

/-! # The slow first refinement

Section 2, Step 1 of the paper on Conjecture 2. Let `n ≥ 8` be a multiple of four. Translating the
left halves of the columns of width `1/n` vertically by `1/4` and the right halves by `-1/4` puts
the boundaries of the blue set at the heights `1/4` and `3/4`, which are lines of the grid of
squares of side `1/n`. In each square exactly one vertical half is then blue, and a quarter turn of
each square, in the direction that moves its blue half to the bottom, gives `A_{1/n}` up to the grid
lines. A smoothing of the step profile of the translations has maximum absolute value `1/4` and
total variation at most `C n`, and all the quarter turns run at the same time. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord Bressan.Speed.Refinement

/-- A flow that carries `A_1` to `A_{1/n}` up to area `η`, at cost at most `C n`, whose speed has
integral at most `1/4 + C/n`. -/
theorem first_refinement : ∃ C > (0:ℝ), ∀ n : ℕ, 4 ∣ n → 8 ≤ n → ∀ η > (0:ℝ),
    ∃ R : Realized,
      volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/(n:ℝ))) ≤ η ∧
      cost R.flow ≤ C * n ∧ SpeedIntegralBound R.flow (1/4 + C/n) := by
  refine ⟨200, by norm_num, ?_⟩
  intro n hn4 hn8 η hη
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn8' : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hε : 0 < η / (6 * (n:ℝ)^2) := by positivity
  obtain ⟨S, cS, sS⟩ := shear_approx hn (show 0 < η/2 by linarith)
  obtain ⟨Q1, c1, s1⟩ := grid_turns hn (fun _ => true) hε
  obtain ⟨Q2, c2, s2⟩ := grid_turns hn (middle n) hε
  obtain ⟨Q3, c3, s3⟩ := grid_turns hn (middle n) hε
  let A := ((S.append Q1).append Q2).append Q3
  have hsq : (n:ℝ)^2 * (η / (6 * (n:ℝ)^2)) = η/6 := by field_simp
  refine ⟨A.R, ?_, ?_, ?_⟩
  · have sub : (A.R.map '' quotientStripes 1) ∆ quotientStripes (1/(n:ℝ)) ⊆
        A.exception ∪ gridLines n := by
      intro x hx
      by_contra hc
      simp only [mem_union, not_or] at hc
      obtain ⟨k, j, u, v, hk, hj, hu, hv, hv2, rfl⟩ := exists_pt hn hc.2
      have hA := A.agrees _ hc.1
      simp only [Function.comp_apply] at hA
      have hid := refine_identity hn4 hn hk hj hu hv hv2
      rw [MeasurableEquiv.image_eq_preimage_symm, mem_symmDiff, mem_preimage, hA] at hx
      tauto
    calc volume.real ((A.R.map '' quotientStripes 1) ∆ quotientStripes (1/(n:ℝ)))
        ≤ volume.real (A.exception ∪ gridLines n) := measureReal_mono sub
      _ ≤ volume.real A.exception + volume.real (gridLines n) := measureReal_union_le _ _
      _ = volume.real A.exception := by simp [Measure.real, gridLines_null n]
      _ ≤ η := A.area.trans_eq (by rw [hsq]; ring)
  · change cost (((S.R.append Q1.R).append Q2.R).append Q3.R).flow ≤ 200 * n
    rw [Realized.cost_append, Realized.cost_append, Realized.cost_append]
    have := Real.pi_le_four
    linarith
  · change SpeedIntegralBound (Concatenation.append (Concatenation.append
      (Concatenation.append S.R.flow Q1.R.flow) Q2.R.flow) Q3.R.flow) _
    have h8 : (0:ℝ) ≤ 8 * (1/(n:ℝ)) := by positivity
    refine speedIntegral_mono (speed_append (speed_append (speed_append
      (speedIntegral_const (by norm_num) sS) (speedIntegral_const h8 s1))
      (speedIntegral_const h8 s2)) (speedIntegral_const h8 s3)) ?_
    have e : (200:ℝ)/n = 200 * (1/n) := by ring
    have : (0:ℝ) < 1/(n:ℝ) := by positivity
    rw [e]
    linarith

end Bressan.Speed
