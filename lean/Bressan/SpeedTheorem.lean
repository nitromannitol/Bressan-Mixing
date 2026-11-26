import Bressan.SpeedBands
import Bressan.SpeedRefinement
import Bressan.SpeedRescale
import Bressan.SpeedTimeChange
import Bressan.FlowDivergence
import Bressan.TorusArea

/-! # Theorem 2 of the paper on Conjecture 2

Section 2 of the paper on Conjecture 2. Step 1 carries `A_1` to `A_{1/n}` slowly. Step 1 again,
rescaled by `n`, carries `A_{1/n}` to `A_{1/n²}`. The flow of Theorem 1 of the paper on Conjecture 1
with `(B, J) = (n, n - 2)`, rescaled by `n²`, carries `A_{1/n²}` to `A_{n^{-n}}`. The three flows
run one after the other have cost at most `C n` and speed with integral at most `1/4 + C/n`, and a
change of time turns this into a bound on the speed at every time. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

private theorem image_trans (e₁ e₂ : Torus ≃ᵐ Torus) (s : Set Torus) :
    (e₁.trans e₂) '' s = e₂ '' (e₁ '' s) := by
  rw [MeasurableEquiv.coe_trans, Set.image_comp]

private theorem image_refl (s : Set Torus) : (MeasurableEquiv.refl Torus) '' s = s := by
  simp

/-- Theorem 2 of the paper on Conjecture 2, for a realized flow on the torus. -/
theorem speed_construction : ∃ C > (0:ℝ), ∀ n : ℕ, 4 ∣ n → 8 ≤ n → ∀ η > (0:ℝ),
    ∃ R : Realized,
      volume.real ((R.map '' quotientHalfBand) ∆ quotientStripes (1/((n^n:ℕ):ℝ))) < η ∧
      cost R.flow ≤ C * n ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖R.flow.velocity t p‖ ≤ 1/4 + C/n := by
  obtain ⟨C₁, hC₁, first⟩ := first_refinement
  obtain ⟨C₂, hC₂, bands⟩ := band_speed
  refine ⟨2*C₁ + 2*C₂ + 1, by positivity, fun n hn4 hn8 η hη => ?_⟩
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨R₁, e₁, c₁, s₁⟩ := first n hn4 hn8 (η/4) (by positivity)
  obtain ⟨Q₂, e₂', c₂', s₂'⟩ := first n hn4 hn8 (η/4) (by positivity)
  obtain ⟨Q₃, e₃', c₃', s₃'⟩ := bands n (n-2) hn8 hn4 (by omega) (η/4) (by positivity)
  obtain ⟨R₂, c₂, sp₂, e₂⟩ := rescale Q₂ n (by omega)
  obtain ⟨R₃, c₃, sp₃, e₃⟩ := rescale Q₃ (n^2) (by positivity)
  let R := (R₁.append R₂).append R₃
  have sR : SpeedIntegralBound R.flow
      ((1/4 + C₁/n) + (1/4 + C₁/n)/(n:ℕ) + C₂*(n + (n-2:ℕ))/((n^2:ℕ):ℝ)) :=
    speed_append (speed_append s₁ (sp₂ _ s₂')) (sp₃ _ s₃')
  obtain ⟨Y, hY1, hYc, hYs⟩ := time_change R.flow sR (δ := 1/(4*n)) (by positivity)
  let R' : Realized :=
    { flow := Y, map := R.map, preserving := R.preserving,
      projects := fun p => by rw [hY1]; exact R.projects p }
  refine ⟨R', ?_, ?_, ?_⟩
  · -- The area errors of the three flows add.
    have h0 := transport_error (MeasurableEquiv.refl Torus) R₁.map R₁.preserving
      quotientHalfBand (quotientStripes 1) (quotientStripes (1/(n:ℝ)))
    simp only [image_refl] at h0
    rw [TorusArea.halfBand_stripes_null, zero_add] at h0
    have e₂n := e₂ n (by omega)
    rw [show n * n = n ^ 2 by ring] at e₂n
    have h1 := transport_error R₁.map R₂.map R₂.preserving
      quotientHalfBand (quotientStripes (1/(n:ℝ))) (quotientStripes (1/((n^2:ℕ):ℝ)))
    have e₃n := e₃ (n^(n-2)) (by positivity)
    rw [show n ^ 2 * n ^ (n - 2) = n ^ n by rw [← pow_add]; congr 1; omega] at e₃n
    have h2 := transport_error (R₁.map.trans R₂.map) R₃.map R₃.preserving
      quotientHalfBand (quotientStripes (1/((n^2:ℕ):ℝ))) (quotientStripes (1/((n^n:ℕ):ℝ)))
    rw [image_trans] at h2
    have hmap : R'.map '' quotientHalfBand = R₃.map '' (R₂.map '' (R₁.map '' quotientHalfBand)) := by
      rw [show R'.map = (R₁.map.trans R₂.map).trans R₃.map from rfl, image_trans, image_trans]
    rw [hmap]
    linarith
  · -- The costs add.
    change cost Y ≤ _
    rw [hYc, Realized.cost_append, Realized.cost_append, c₂, c₃]
    have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    nlinarith
  · -- The change of time bounds the speed at every time.
    intro t ht p
    refine (hYs t ht p).trans ?_
    have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have a1 : (1/4 + C₁/n)/(n:ℕ) ≤ 1/(4*n) + C₁/n := by
      rw [div_le_iff₀ npos]
      field_simp
      nlinarith
    have a2 : C₂*(n + (n-2:ℕ))/((n^2:ℕ):ℝ) ≤ 2*C₂/n := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) npos]
      nlinarith [mul_nonneg (mul_nonneg hC₂.le npos.le) (sub_nonneg.mpr hn2)]
    have a3 : (2*C₁ + 2*C₂ + 1)/n = C₁/n + C₁/n + 2*C₂/n + 1/(4*n) + 1/(4*n) + 1/(2*n) := by
      field_simp
      ring
    rw [a3]
    have : 0 < 1/(2*(n:ℝ)) := by positivity
    linarith

end Bressan.Speed

namespace Bressan.Separation
open Bressan.Repair Bressan.Speed

/-- Theorem 2 of the paper on Conjecture 2. -/
theorem speed_theorem : SpeedTheorem := by
  obtain ⟨C, hC, H⟩ := speed_construction
  refine ⟨C, hC, fun n hn4 hn8 η hη => ?_⟩
  obtain ⟨R, err, price, speed⟩ := H n hn4 hn8 η hη
  refine ⟨R.flow, R.flow.divergence_free, ?_, price, speed⟩
  have hX := finalColor_eq_project_ae R.flow R.map R.projects
  have hM : 0 < n ^ n := pow_pos (by omega) n
  rw [(TorusArea.cell_error hM R.flow _
    (R.map.measurableSet_image.mpr quotientHalfBand_measurable) hX).1]
  exact err

end Bressan.Separation
