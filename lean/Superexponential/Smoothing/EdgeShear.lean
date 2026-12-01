import Superexponential.Smoothing.ShearFlow

/-! A vertical strip can end at the seam of a fundamental cell. Shrinking it
slightly gives an interior strip with the same action bound.

Adapted from `lean/Bressan/EdgeShear.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
namespace Superexponential.Smoothing.Shear

theorem approximate_closed_cell_strip {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (height : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (X : IncompressibleFlow) (bad : Set Plane), MeasurableSet bad ∧
      volume (unitCell ∩ bad) ≤ ENNReal.ofReal η ∧ cost X ≤ 2 * |height| ∧
      ∀ p ∉ bad, X.trajectory 1 p = p +
        (if a < Int.fract (horizontal p) ∧ Int.fract (horizontal p) ≤ b then height else 0) • vertical := by
  let δ := min ((b-a)/4) (η/8)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hd₁ : δ ≤ (b-a)/4 := min_le_left _ _
  have hd₂ : δ ≤ η/8 := min_le_right _ _
  obtain ⟨X, E, hE, hbudget, hcost, hagree⟩ := approximate_pulse
    (show 0 < a+δ by linarith) (show a+δ < b-δ by linarith) (show b-δ < 1 by linarith)
    height (show 0 < η/2 by linarith)
  let U := Icc a (a+δ) ∪ Icc (b-δ) b
  let F := (fun p : Plane => Int.fract (horizontal p)) ⁻¹' U
  have mF : MeasurableSet F := (measurableSet_Icc.union measurableSet_Icc).preimage
    (measurable_fract.comp horizontal.continuous.measurable)
  have hF : volume (unitCell ∩ F) ≤ ENNReal.ofReal (δ+δ) := by
    have sub : unitCell ∩ F ⊆ coords ⁻¹' (U ×ˢ Ico (0:ℝ) 1) := by
      intro p h
      have hU : Int.fract (p 0) ∈ U := h.2
      rw [Int.fract_eq_self.2 (h.1 0)] at hU
      exact ⟨hU,h.1 1⟩
    calc
      _ ≤ _ := measure_mono sub
      _ = volume (U ×ˢ Ico (0:ℝ) 1) := coords_preserves.measure_preimage_equiv _
      _ = volume U := by simp [Measure.volume_eq_prod, Measure.prod_prod]
      _ ≤ _ := measure_union_le _ _
      _ = _ := by simp [Real.volume_Icc,ENNReal.ofReal_add hd.le hd.le]
  refine ⟨X,E ∪ F,hE.union mF,?_,hcost,?_⟩
  · rw [inter_union_distrib_left]
    apply (measure_union_le _ _).trans
    apply (add_le_add hbudget hF).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro p hp
    rw [hagree p (fun h => hp (Or.inl h))]
    have outside : Int.fract (horizontal p) ∉ U := fun h => hp (Or.inr h)
    have eq : (a+δ < Int.fract (horizontal p) ∧ Int.fract (horizontal p) ≤ b-δ) ↔
        (a < Int.fract (horizontal p) ∧ Int.fract (horizontal p) ≤ b) := by
      constructor
      · rintro ⟨h₁,h₂⟩; constructor <;> linarith
      · rintro ⟨h₁,h₂⟩
        exact ⟨lt_of_not_ge (fun h => outside (Or.inl ⟨h₁.le,h⟩)),
          (lt_of_not_ge (fun h => outside (Or.inr ⟨h,h₂⟩))).le⟩
    simp_rw [eq]

end Superexponential.Smoothing.Shear
