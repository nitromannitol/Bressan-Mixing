import Bressan.ShortPaperSobolev
import Bressan.Counterexample
import Bressan.FlowDivergence

/-! One band approximation gives both estimates in Theorem 1.1. -/
noncomputable section

open Set MeasureTheory
open scoped ContDiff symmDiff

namespace Bressan.ShortPaper
open Chord

/-- Theorem 1.1, with the disk estimate and the dual Sobolev estimate for the same flow. -/
theorem theorem_1_1 :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∃ X : IncompressibleFlow,
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
        cost X ≤ C * Chord.logScale ε / Real.log (Chord.logScale ε) ∧
        (∀ p : Plane, Chord.deviation X ε p ≤ ε) ∧
        ∀ g : Plane → ℝ, ContDiff ℝ ∞ g → (∀ p k, g (p + lattice k) = g p) →
          |pairing (finalColor X) g| ≤ ε * testNorm g := by
  obtain ⟨C, hC, finite⟩ := finite_band_construction
  refine ⟨64 * C, by positivity, Real.exp (-4), Real.exp_pos _, ?_⟩
  intro ε hε
  have hp : 0 < ε := hε.1
  have hεs : ε < 1 / 4 := by
    calc
      ε < Real.exp (-4) := hε.2
      _ < 1 / 4 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp 4])
  let L := logScale ε
  let L₂ := logScale (ε ^ 2)
  have hL : 4 ≤ L := by
    have m := Real.log_le_log hε.1 hε.2.le
    rw [Real.log_exp] at m
    unfold L logScale
    rw [one_div, Real.log_inv]
    linarith
  have hdouble : L₂ = 2 * L := by
    simp only [L₂, L, logScale, one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    ring
  have hL₂ : 4 ≤ L₂ := by linarith
  let n := SmallRadii.order L₂
  obtain ⟨divis, eight, upper, _, _⟩ := SmallRadii.order_bounds hL₂
  have hn : 0 < n := by change 0 < SmallRadii.order L₂; omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hM : 0 < n ^ n := pow_pos hn _
  let h := 1 / ((n ^ n : ℕ) : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have mesh : h ≤ ε ^ 2 := by
    have hm : h ≤ ε ^ 2 / n := by
      simpa [h, n, L₂, logScale] using SmallRadii.mesh_le (sq_pos_of_pos hε.1) hL₂
    exact hm.trans (div_le_self (sq_nonneg _) hnr)
  obtain ⟨X, A, hA, color, err, act⟩ := finite n n eight divis hn (h ^ 2) (sq_pos_of_pos hh)
  refine ⟨X, X.divergence_free, ?_, ?_, ?_⟩
  · have logpos : 0 < Real.log L := Real.log_pos (by linarith)
    have logmono : Real.log L ≤ Real.log L₂ := Real.log_le_log (by linarith) (by linarith)
    calc
      _ ≤ C * ((n : ℝ) + n) := act
      _ ≤ 32 * C * L₂ / Real.log L₂ := by
        change (n : ℝ) ≤ _ at upper
        calc
          _ = 2 * C * n := by ring
          _ ≤ 2 * C * (16 * L₂ / Real.log L₂) :=
            mul_le_mul_of_nonneg_left upper (by positivity)
          _ = _ := by ring
      _ ≤ 32 * C * L₂ / Real.log L :=
        div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * C * L₂) logpos logmono
      _ = _ := by change _ = 64 * C * L / Real.log L; rw [hdouble]; ring
  · intro p
    have area : volume.real (Metric.ball p ε ∩ finalColor X) =
        volume.real (Metric.ball p ε ∩ Repair.project ⁻¹' A) :=
      measureReal_congr ((ae_eq_refl (Metric.ball p ε)).inter color)
    unfold deviation
    rw [area]
    refine (uniform_disk_density hM hε.1 (by linarith) A hA err p).trans ?_
    change h / (2 * Real.pi * ε) + h ^ 2 / (Real.pi * ε ^ 2) ≤ ε
    have hπ := Real.pi_gt_three
    have p₁ : h / (2 * Real.pi * ε) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ Real.pi - 1 by linarith)]
    have p₂ : h ^ 2 / (Real.pi * ε ^ 2) ≤ ε / 2 := by
      have hsq := pow_le_pow_left₀ hh.le mesh 2
      have hsmall : ε ^ 2 ≤ ε / 2 := by nlinarith [mul_nonneg hε.1.le (show 0 ≤ 1 / 2 - ε by linarith)]
      have b := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ε)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith) (show 0 ≤ ε / 2 * ε ^ 2 by positivity)]
    linarith
  · intro g hg per
    rw [pairing_congr_ae color]
    have eq : volume.real (((Repair.project ⁻¹' A) ∆ lowerStripes h) ∩ unitCell) =
        volume.real (A ∆ quotientStripes h) := by
      rw [TorusArea.lowerStripes_eq hM, ← preimage_symmDiff, measureReal_def,
        TorusArea.cell_volume (hA.symmDiff (measurable_quotientStripes h))]
      rfl
    have hb := band_pairing_bound hM (TorusArea.project_measurable hA) (by rw [eq, symmDiff_comm]; exact err) hg per
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    change 9 / 8 * h ≤ ε
    nlinarith [mul_nonneg hε.1.le (show 0 ≤ 1 / 4 - ε by linarith)]

end Bressan.ShortPaper
