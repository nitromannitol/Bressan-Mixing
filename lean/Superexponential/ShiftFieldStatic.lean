import Superexponential.ShiftFieldIntegral

/-!
# Lemma A.1 for shifts: the field

The field `shiftField α β s` of a shift is measurable, bounded by `|s|` and divergence-free, and
its total variation is at most `2 |s|` (`shiftFieldStatic`). Lifted to the plane it is
`(0, f(p₀))` with the profile `f` of the shift, so that its integral against `∂₂φ` over the unit
cell is `∫₀¹ f(x) ∫₀¹ ∂₂φ(x, y) dy dx = 0`, and its integral against the divergence of a matrix
field of norm at most one reduces to the horizontal derivative of the entry `ψ₂₁`, estimated in
`abs_integral_profile_mul_partial_le`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace Superexponential

theorem divergence_eq {F : Plane → Plane} {p : Plane} (hF : DifferentiableAt ℝ F p) :
    divergence F p = fderiv ℝ (fun q => F q 0) p (planePoint 1 0) + fderiv ℝ (fun q => F q 1) p (planePoint 0 1) := by
  have key : ∀ i : Fin 2, fderiv ℝ (fun q => F q i) p = (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp
      (fderiv ℝ F p) := fun i =>
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  rw [key 0, key 1]
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  have e0 : planePoint 1 0 = EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp [planePoint]
  have e1 : planePoint 0 1 = EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp [planePoint]
  rw [e0, e1]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem measurable_shiftField (α β s : ℝ) : Measurable (shiftField α β s) := by
  classical
  have hc : IsClosed ((fun t : ℝ => (t : UnitAddCircle)) '' Icc α β) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hm : MeasurableSet (column α β) := by
    have : column α β = Prod.fst ⁻¹' ((fun t : ℝ => (t : UnitAddCircle)) '' Icc α β) := by
      ext z; constructor
      · rintro ⟨t, ht, e⟩; exact ⟨t, ht, e⟩
      · rintro ⟨t, ht, e⟩; exact ⟨t, ht, e⟩
    rw [this]
    exact (hc.measurableSet).preimage measurable_fst
  unfold shiftField
  exact Measurable.ite hm measurable_const measurable_const

theorem norm_pt_zero (s : ℝ) : ‖planePoint 0 s‖ = |s| := by
  simp [planePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

theorem norm_shiftField_le (α β s : ℝ) (z : TwoTorus) : ‖shiftField α β s z‖ ≤ |s| := by
  classical
  unfold shiftField
  split_ifs
  · exact (norm_pt_zero s).le
  · simp

/-- The field of a shift is divergence-free. -/
theorem divergenceFree_shiftField (α β s : ℝ) : DivergenceFree (shiftField α β s) := by
  rintro φ ⟨hφ, hper⟩
  have hg : Continuous (fun p : Plane => fderiv ℝ φ p (planePoint 0 1)) := continuous_fderiv_apply hφ _
  have : ∀ p : Plane, fderiv ℝ φ p (shiftField α β s (project p)) =
      shiftProfile α β s (p 0) * fderiv ℝ φ p (planePoint 0 1) := fun p => by
    rw [shiftField_project, map_smul, smul_eq_mul]
  simp_rw [this]
  rw [integral_unitCell_mul (measurable_shiftProfile α β s) (abs_shiftProfile_le α β s) hg]
  simp [integral_partial_snd hφ hper]

/-- The total variation of the field of a shift is at most `2 |s|`. -/
theorem totalVariation_shiftField_le {α β : ℝ} (s : ℝ) (h₁ : α ≤ β) (h₂ : β ≤ α + 1) :
    totalVariation (shiftField α β s) ≤ ENNReal.ofReal (2 * |s|) := by
  unfold totalVariation
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hn => ENNReal.ofReal_le_ofReal ?_
  set u : Plane → ℝ := fun p => ψ 1 p 0 with hu
  set w : Plane → ℝ := fun p => ψ 1 p 1 with hw
  have hψ1 := hψ 1
  have hudiff : ContDiff ℝ ∞ u := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp hψ1.1
  have hwdiff : ContDiff ℝ ∞ w := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp hψ1.1
  have huper : ∀ p k, u (p + lattice k) = u p := fun p k => by simp only [hu, hψ1.2]
  have hwper : ∀ p k, w (p + lattice k) = w p := fun p k => by simp only [hw, hψ1.2]
  have hnorm : ∀ p, ‖ψ 1 p‖ ≤ 1 := fun p => by
    have := Finset.single_le_sum (f := fun i => ‖ψ i p‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (1 : Fin 2))
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (this.trans (hn p))
  have hub : ∀ p, |u p| ≤ 1 := fun p => by
    have := PiLp.norm_apply_le (ψ 1 p) 0
    rw [Real.norm_eq_abs] at this
    exact this.trans (hnorm p)
  have hint : ∀ p : Plane, ∑ i, shiftField α β s (project p) i * divergence (ψ i) p =
      shiftProfile α β s (p 0) *
        (fderiv ℝ u p (planePoint 1 0) + fderiv ℝ w p (planePoint 0 1)) := fun p => by
    rw [Fin.sum_univ_two, shiftField_project, divergence_eq
      ((hψ 1).1.differentiable (by decide)).differentiableAt]
    simp only [planePoint]
    simp
    exact Or.inl rfl
  simp_rw [hint]
  rw [integral_unitCell_mul (measurable_shiftProfile α β s) (abs_shiftProfile_le α β s)
    (g := fun p => fderiv ℝ u p (planePoint 1 0) + fderiv ℝ w p (planePoint 0 1))
    ((continuous_fderiv_apply hudiff _).add (continuous_fderiv_apply hwdiff _))]
  have hK : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, (fderiv ℝ u (planePoint x y) (planePoint 1 0) + fderiv ℝ w (planePoint x y) (planePoint 0 1)) =
      ∫ y in (0 : ℝ)..1, fderiv ℝ u (planePoint x y) (planePoint 1 0) := fun x => by
    have iu : IntervalIntegrable (fun y => fderiv ℝ u (planePoint x y) (planePoint 1 0)) volume 0 1 :=
      ((continuous_partial hudiff (planePoint 1 0)).comp (Continuous.prodMk_right x)).intervalIntegrable _ _
    have iw : IntervalIntegrable (fun y => fderiv ℝ w (planePoint x y) (planePoint 0 1)) volume 0 1 :=
      ((continuous_partial hwdiff (planePoint 0 1)).comp (Continuous.prodMk_right x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add iu iw, integral_partial_snd hwdiff hwper, add_zero]
  simp_rw [hK]
  exact (le_abs_self _).trans (abs_integral_profile_mul_partial_le hudiff huper hub s h₁ h₂)

/-- Lemma A.1 for shifts, the field: it is measurable, bounded by `|s|`, divergence-free, with
total variation at most `2 |s|`. -/
theorem shiftFieldStatic : ShiftFieldStatic := fun α β s h₁ h₂ =>
  ⟨measurable_shiftField α β s, norm_shiftField_le α β s, divergenceFree_shiftField α β s,
    totalVariation_shiftField_le s h₁ h₂⟩

end Superexponential
