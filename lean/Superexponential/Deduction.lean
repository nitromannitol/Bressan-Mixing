import Superexponential.Steps

/-!
# Theorem 1.2 from Proposition 1.3 and the three steps

The proof of Theorem 1.2 in Appendix A of the paper: let `n = ⌈2M⌉`, so that `n^{-n} ≤ ε²`;
Proposition 1.3 with `J = n` gives moves of total cost at most `2 C₁ n ≤ 6 C₁ M` carrying `A` to
`A_h` with `h ≤ ε²`. A smooth flow realizes them up to an exceptional set of area `ε³/16`, at cost
at most `C₂` times theirs, and the chord estimate bounds the deviation in every ball of radius `ε`
by `ε/(2π) + ε/(2π) ≤ ε`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

/-- `n^n ≥ M^{2M}` when `n ≥ 2M` and `M ≥ 1`, in the form `exp(-2 M log M) ≥ 1 / n^n`. -/
private theorem inv_pow_self_le {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 2 * M ≤ n) :
    1 / (n : ℝ) ^ n ≤ Real.exp (-(M * Real.log M)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlog : Real.log M ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  have key : 2 * M * Real.log M ≤ n * Real.log n :=
    mul_le_mul hn hlog hlogM hn0.le
  rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hn0 n), Real.log_pow, one_div,
    ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

/-- Theorem 1.2 follows from Proposition 1.3, the smooth realization of moves, the injectivity of
their composition and the chord estimate. -/
theorem main_of_steps (hR : SmoothRealization) (hI : ComposeInjective) (hC : ChordEstimate) :
    Discrete → Main := by
  rintro ⟨C₁, hC₁, disc⟩
  obtain ⟨C₂, hC₂, real⟩ := hR
  refine ⟨6 * C₁ * C₂, by positivity, fun M hM => ?_⟩
  set ε := Real.exp (-(M * Real.log M)) with hε
  have εpos : 0 < ε := Real.exp_pos _
  have εle : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by linarith) (Real.log_nonneg hM)
  set n : ℕ := ⌈2 * M⌉₊ with hn
  have hn2 : 2 * M ≤ n := Nat.le_ceil _
  have hn3 : (n : ℝ) < 2 * M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨ms, valid, msCost, N, hN, null⟩ := disc n n hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have Npos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos hnpos n) hN
    exact_mod_cast this
  have Npos' : (0 : ℝ) < N := by exact_mod_cast Npos
  set η := ε ^ 3 / 16 with hη
  obtain ⟨X, Φ, G, div, mp, comm, hG, agree, costX⟩ := real ms valid η (by positivity)
  refine ⟨X, div, ?_, fun p => ?_⟩
  · calc cost X ≤ C₂ * totalCost ms := costX
      _ ≤ C₂ * (C₁ * (n + n)) := mul_le_mul_of_nonneg_left msCost hC₂.le
      _ ≤ 6 * C₁ * C₂ * M := by nlinarith [mul_pos hC₁ hC₂]
  · refine (hC X Φ (compose ms) G N ε η mp comm hG agree (hI ms valid) null Npos εpos εle p).trans ?_
    have mesh : 1 / (N : ℝ) ≤ ε ^ 2 :=
      (one_div_le_one_div_of_le (pow_pos hnpos n) hN).trans (inv_pow_self_le hM hn2)
    have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have t₁ : 1 / (2 * Real.pi * ε * N) ≤ ε / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ Npos'] at mesh
      nlinarith [Real.pi_pos]
    have t₂ : 8 * η / (Real.pi * ε ^ 2) = ε / (2 * Real.pi) := by
      rw [hη]
      field_simp
      ring
    have t₃ : ε / (2 * Real.pi) + ε / (2 * Real.pi) ≤ ε := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Superexponential
