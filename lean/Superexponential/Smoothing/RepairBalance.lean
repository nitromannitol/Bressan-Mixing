import Superexponential.Smoothing.Repair

/-! # Measurable balancing steps and the bad-cell budget

Adapted from `lean/Bressan/RepairBalance.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal

/-- An arbitrary finite-area measurable color in a width-`2*w` vertical
slab has exactly half its area in some translated width-`w` column.
This is the continuum selection step used for the horizontal cyclic shift.
Applying it to swapped coordinates supplies the vertical shift. -/
theorem exists_balanced_column (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hfin : volume E ≠ ∞) (a w : ℝ) (hw : 0 ≤ w)
    (hsub : E ⊆ Ioc a (a+2*w) ×ˢ univ) :
    ∃ t ∈ Icc a (a+w), volume.real (E ∩ (Ioc t (t+w) ×ˢ univ)) = volume.real E/2 := by
  classical
  let F : ℝ × ℝ → ℝ := E.indicator 1
  have hF : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hfin)
  let slice (x : ℝ) := ∫ y, F (x,y)
  have hs : Integrable slice := hF.integral_prod_left
  have formula (l u : ℝ) (hlu : l ≤ u) :
      (∫ x in l..u, slice x) = volume.real (E ∩ (Ioc l u ×ˢ univ)) := by
    rw [intervalIntegral.integral_of_le hlu]
    calc
      _ = ∫ p in Ioc l u ×ˢ univ, F p ∂volume.prod volume := by
        simpa only [setIntegral_univ, slice] using
          (setIntegral_prod (s := Ioc l u) (t := (univ : Set ℝ)) F hF.integrableOn).symm
      _ = _ := by
        dsimp only [F]
        rw [integral_indicator_one hE, measureReal_restrict_apply hE]
        rfl
  obtain ⟨t, ht, he⟩ := exists_balanced_half slice hs a w hw
  rw [formula t (t+w) (by linarith), formula a (a+2*w) (by linarith),
    inter_eq_left.mpr hsub] at he
  exact ⟨t, ht, he⟩

/-- Arbitrary leaf-wise comparisons between blue fractions and ordered
failed-pair masses, with both normalized by the relevant square's area. -/
def compareLeaves (P : ℝ → ℝ → Prop) : {n : ℕ} → Grid n → Grid n → Prop
  | _, .leaf x, .leaf y => P x y
  | _, .split f, .split g => ∀ i, compareLeaves P (f i) (g i)

/-- The mass deficit inequality for the two opposite colors charges every
bad leaf by at least one quarter of its area. No independence is assumed. -/
theorem bad_of_failed_pairs {n : ℕ} (colors failures : Grid n)
    (h : compareLeaves (fun p d => 0 ≤ d ∧ 1/2-d ≤ p ∧ 1/2-d ≤ 1-p)
      colors failures) : bad colors ≤ 4 * blue failures := by
  induction colors with
  | leaf p =>
    cases failures with
    | leaf d =>
      change 0 ≤ d ∧ 1/2-d ≤ p ∧ 1/2-d ≤ 1-p at h
      simp only [bad,blue]
      split
      · linarith [h.1]
      · rename_i hb
        push Not at hb
        by_cases hl : 1/4 ≤ p
        · linarith [hb hl, h.2.2]
        · linarith [h.2.1]
  | split f ih =>
    cases failures with
    | split g =>
      simp only [bad, blue, mean]
      linarith [ih 0 (g 0) (h 0), ih 1 (g 1) (h 1),
                ih 2 (g 2) (h 2), ih 3 (g 3) (h 3)]

end Superexponential.Smoothing.Repair
