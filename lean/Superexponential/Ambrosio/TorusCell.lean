import Superexponential.Ambrosio.MollifyBasic
import Superexponential.Ambrosio.Statements
import Superexponential.Appendix

/-!
# Integrals over the unit cell of periodic functions

Translation invariance of the cell integral of a periodic function, and integration by parts on the
torus for smooth periodic functions.  The cell integral is computed as an iterated integral in the
coordinates `(s, t)` of the plane.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential.Ambrosio.Mollify

/-- Coordinates on the plane. -/
def cc : Plane ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 _).symm.trans MeasurableEquiv.finTwoArrow

theorem cc_preserves : MeasurePreserving cc volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The point with coordinates `(s, t)`. -/
def pt (s t : ℝ) : Plane := WithLp.toLp 2 ![s, t]

theorem cc_pt (s t : ℝ) : cc (pt s t) = (s, t) := by
  simp [cc, pt, MeasurableEquiv.finTwoArrow]

theorem cc_symm (q : ℝ × ℝ) : cc.symm q = pt q.1 q.2 := by
  apply cc.injective
  rw [cc_pt]; simp

theorem pt_zero (s t : ℝ) : pt s t 0 = s := rfl
theorem pt_one (s t : ℝ) : pt s t 1 = t := rfl

theorem unitCell_eq : unitCell = cc ⁻¹' (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) := by
  ext p
  simp only [unitCell, mem_setOf_eq, mem_preimage, mem_prod, Fin.forall_fin_two]
  rfl

theorem integrableOn_cell_iff {E : Type*} [NormedAddCommGroup E] (F : Plane → E) :
    IntegrableOn F unitCell ↔
      IntegrableOn (fun q : ℝ × ℝ => F (pt q.1 q.2)) (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) := by
  rw [unitCell_eq]
  have := cc_preserves.integrableOn_comp_preimage cc.measurableEmbedding
    (f := fun q : ℝ × ℝ => F (cc.symm q)) (s := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
  simp only [cc_symm] at this
  have e : (fun q : ℝ × ℝ => F (pt q.1 q.2)) ∘ cc = F := by
    funext p
    simp only [Function.comp, ← cc_symm, MeasurableEquiv.symm_apply_apply]
  rwa [e] at this

theorem cell_integral_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Plane → E) :
    ∫ p in unitCell, F p = ∫ q in Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1, F (pt q.1 q.2) := by
  rw [unitCell_eq]
  have := cc_preserves.setIntegral_preimage_emb cc.measurableEmbedding
    (fun q : ℝ × ℝ => F (cc.symm q)) (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
  simpa [cc_symm] using this

theorem cell_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Plane → E} (hF : IntegrableOn F unitCell) :
    ∫ p in unitCell, F p = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F (pt s t) := by
  rw [cell_integral_prod, Measure.volume_eq_prod, setIntegral_prod]
  · simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  · exact (integrableOn_cell_iff F).1 hF

theorem cell_integral_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Plane → E} (hF : IntegrableOn F unitCell) :
    ∫ p in unitCell, F p = ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, F (pt s t) := by
  rw [cell_integral_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm]
  · simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  · rw [Measure.prod_restrict]
    exact (integrableOn_cell_iff F).1 hF

/-- `F` is `ℤ²`-periodic. -/
def IsPer {E : Type*} (F : Plane → E) : Prop := ∀ p k, F (p + lattice k) = F p

theorem pt_eq (s t : ℝ) :
    pt s t = s • (EuclideanSpace.single 0 1 : Plane) + t • (EuclideanSpace.single 1 1 : Plane) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single]

theorem continuous_pt : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) := by
  simp only [pt_eq]
  fun_prop

theorem unitCell_subset_closedBall : unitCell ⊆ Metric.closedBall (0 : Plane) 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h : ∀ i, p i ^ 2 ≤ 1 := fun i => by
    have := hp i; simp only [mem_Ico] at this; nlinarith [this.1, this.2]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith [h 0, h 1]

theorem measurableSet_unitCell : MeasurableSet unitCell := by
  rw [unitCell_eq]
  exact cc.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem integrableOn_cell_of_bdd {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hm : AEStronglyMeasurable F (volume.restrict unitCell)) {B : ℝ} (hB : ∀ p, ‖F p‖ ≤ B) :
    IntegrableOn F unitCell := by
  haveI : IsFiniteMeasure (volume.restrict unitCell) :=
    ⟨by simpa using volume_unitCell_ne_top.lt_top⟩
  exact Integrable.of_bound hm B (Filter.Eventually.of_forall hB)

theorem iUnion_cell_translates :
    (⋃ k : Fin 2 → ℤ, (fun x : Plane => x - lattice k) ⁻¹' unitCell) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i⌋, fun i => ?_⟩
  simp [lattice, Int.fract_nonneg, Int.fract_lt_one, Int.self_sub_floor]

theorem aestronglyMeasurable_of_cell {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hF : IsPer F) (h : AEStronglyMeasurable F (volume.restrict unitCell)) :
    AEStronglyMeasurable F (volume : Measure Plane) := by
  have e : (volume : Measure Plane) =
      volume.restrict (⋃ k : Fin 2 → ℤ, (fun x : Plane => x - lattice k) ⁻¹' unitCell) := by
    rw [iUnion_cell_translates, Measure.restrict_univ]
  rw [e, aestronglyMeasurable_iUnion_iff]
  intro k
  have hF' : F = F ∘ (fun x : Plane => x - lattice k) := by
    funext x
    have := hF (x - lattice k) k
    simp only [sub_add_cancel] at this
    exact this
  rw [hF']
  exact h.comp_quasiMeasurePreserving
    ((measurePreserving_sub_right volume (lattice k)).restrict_preimage
      measurableSet_unitCell).quasiMeasurePreserving

theorem aestronglyMeasurable_shift {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hF : IsPer F) (h : AEStronglyMeasurable F (volume.restrict unitCell)) (a : Plane) :
    AEStronglyMeasurable (fun x => F (x + a)) (volume.restrict unitCell) :=
  ((aestronglyMeasurable_of_cell hF h).comp_quasiMeasurePreserving
    (measurePreserving_add_right volume a).quasiMeasurePreserving).restrict

theorem integrableOn_cell_of_continuous {E : Type*} [NormedAddCommGroup E] {F : Plane → E}
    (hc : Continuous F) : IntegrableOn F unitCell :=
  (hc.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall (0 : Plane) 2)).mono_set
    unitCell_subset_closedBall

/-- A continuous periodic function is bounded. -/
theorem periodic_bounded {E : Type*} [NormedAddCommGroup E] {F : Plane → E} (hF : IsPer F)
    (hc : Continuous F) : ∃ B, ∀ p, ‖F p‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun p => ?_⟩
  let q : Plane := WithLp.toLp 2 (fun i => Int.fract (p i))
  have hq : q ∈ unitCell := fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have : p = q + lattice (fun i => ⌊p i⌋) := by
    ext i
    exact (Int.fract_add_floor (p i)).symm
  rw [this, hF]
  exact hB q (unitCell_subset_closedBall hq)

theorem pt_add_one_left (s t : ℝ) : pt (s + 1) t = pt s t + lattice ![1, 0] := by
  ext i; fin_cases i <;> simp [pt, lattice]

theorem pt_add_one_right (s t : ℝ) : pt s (t + 1) = pt s t + lattice ![0, 1] := by
  ext i; fin_cases i <;> simp [pt, lattice]

theorem pt_add (s t : ℝ) (a : Plane) : pt s t + a = pt (s + a 0) (t + a 1) := by
  ext i; fin_cases i <;> simp [pt]

/-- The cell integral of a bounded measurable periodic function is invariant under translation. -/
theorem cell_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Plane → E} (hF : IsPer F) (_hm : Measurable F) {B : ℝ} (hB : ∀ p, ‖F p‖ ≤ B)
    (a : Plane) : ∫ x in unitCell, F (x + a) = ∫ x in unitCell, F x := by
  by_cases hS : AEStronglyMeasurable F (volume.restrict unitCell)
  swap
  · have hS' : ¬ AEStronglyMeasurable (fun x => F (x + a)) (volume.restrict unitCell) := by
      intro h
      have hper : IsPer (fun x => F (x + a)) := fun p k => by
        show F (p + lattice k + a) = F (p + a)
        rw [add_right_comm]; exact hF _ _
      have := aestronglyMeasurable_shift hper h (-a)
      exact hS (by simpa using this)
    rw [integral_undef (fun h => hS' h.1), integral_undef (fun h => hS h.1)]
  have h1 : IntegrableOn (fun x => F (x + a)) unitCell :=
    integrableOn_cell_of_bdd (aestronglyMeasurable_shift hF hS a) (fun p => hB _)
  have h2 : IntegrableOn F unitCell := integrableOn_cell_of_bdd hS hB
  rw [cell_integral h1, cell_integral h2]
  set G : ℝ → ℝ → E := fun s t => F (pt s t) with hG
  have hs : ∀ s t, G (s + 1) t = G s t := fun s t => by
    simp only [hG, pt_add_one_left]
    exact hF _ _
  have ht : ∀ s t, G s (t + 1) = G s t := fun s t => by
    simp only [hG, pt_add_one_right]
    exact hF _ _
  have e : ∀ s t, F (pt s t + a) = G (s + a 0) (t + a 1) := fun s t => by
    simp only [hG, pt_add]
  simp only [e]
  have hin : ∀ s, ∫ t in (0:ℝ)..1, G (s + a 0) (t + a 1) = ∫ t in (0:ℝ)..1, G (s + a 0) t := by
    intro s
    rw [intervalIntegral.integral_comp_add_right (fun t => G (s + a 0) t) (a 1)]
    have hp : Function.Periodic (G (s + a 0)) 1 := fun t => ht _ t
    have := hp.intervalIntegral_add_eq (a 1) 0
    simpa [add_comm] using this
  simp only [hin]
  have hp : Function.Periodic (fun s => ∫ t in (0:ℝ)..1, G s t) 1 := fun s => by
    simp only [hs]
  rw [intervalIntegral.integral_comp_add_right (fun s => ∫ t in (0:ℝ)..1, G s t) (a 0)]
  have := hp.intervalIntegral_add_eq (a 0) 0
  simpa [add_comm] using this

theorem hasDerivAt_pt_left (s t : ℝ) :
    HasDerivAt (fun s => pt s t) (EuclideanSpace.single 0 1 : Plane) s := by
  simp only [pt_eq]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 1 : Plane)).add_const
    (t • (EuclideanSpace.single 1 1 : Plane))

theorem hasDerivAt_pt_right (s t : ℝ) :
    HasDerivAt (fun t => pt s t) (EuclideanSpace.single 1 1 : Plane) t := by
  simp only [pt_eq]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 1 1 : Plane)).const_add
    (s • (EuclideanSpace.single 0 1 : Plane))

theorem cell_integral_fderiv {H : Plane → ℝ} (hH : IsPeriodicTest H) (j : Fin 2) :
    ∫ p in unitCell, fderiv ℝ H p (EuclideanSpace.single j 1) = 0 := by
  have hcont : Continuous fun p => fderiv ℝ H p (EuclideanSpace.single j 1) :=
    (hH.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hcp : Continuous fun q : ℝ × ℝ => fderiv ℝ H (pt q.1 q.2) (EuclideanSpace.single j 1) :=
    hcont.comp continuous_pt
  fin_cases j
  · rw [cell_integral_symm (integrableOn_cell_of_continuous hcont)]
    have : ∀ t, ∫ s in (0:ℝ)..1, fderiv ℝ H (pt s t) (EuclideanSpace.single 0 1) = 0 := by
      intro t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => H (pt s t))]
      · have := hH.2 (pt 0 t) ![1, 0]
        rw [← pt_add_one_left, zero_add] at this
        simp [this]
      · intro s _
        exact (hd (pt s t)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt_left s t)
      · exact (hcp.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable _ _
    simp [this]
  · rw [cell_integral (integrableOn_cell_of_continuous hcont)]
    have : ∀ s, ∫ t in (0:ℝ)..1, fderiv ℝ H (pt s t) (EuclideanSpace.single 1 1) = 0 := by
      intro s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => H (pt s t))]
      · have := hH.2 (pt s 0) ![0, 1]
        rw [← pt_add_one_right, zero_add] at this
        simp [this]
      · intro t _
        exact (hd (pt s t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt_right s t)
      · exact (hcp.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
    simp [this]

/-- Integration by parts on the torus for smooth periodic functions. -/
theorem cell_ibp {f g : Plane → ℝ} (hf : IsPeriodicTest f) (hg : IsPeriodicTest g) (j : Fin 2) :
    ∫ p in unitCell, fderiv ℝ f p (EuclideanSpace.single j 1) * g p =
      -∫ p in unitCell, f p * fderiv ℝ g p (EuclideanSpace.single j 1) := by
  have hprod : IsPeriodicTest (fun p => f p * g p) :=
    ⟨hf.1.mul hg.1, fun p k => by simp only [hf.2, hg.2]⟩
  have h0 := cell_integral_fderiv hprod j
  have hdf : Continuous fun p => fderiv ℝ f p (EuclideanSpace.single j 1) :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg : Continuous fun p => fderiv ℝ g p (EuclideanSpace.single j 1) :=
    (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have e : ∀ p, fderiv ℝ (fun p => f p * g p) p (EuclideanSpace.single j 1) =
      fderiv ℝ f p (EuclideanSpace.single j 1) * g p +
        f p * fderiv ℝ g p (EuclideanSpace.single j 1) := fun p => by
    rw [fderiv_fun_mul (hf.1.differentiable (by simp) p) (hg.1.differentiable (by simp) p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [e] at h0
  have hi1 : IntegrableOn (fun p => fderiv ℝ f p (EuclideanSpace.single j 1) * g p) unitCell :=
    integrableOn_cell_of_continuous (hdf.mul hg.1.continuous)
  have hi2 : IntegrableOn (fun p => f p * fderiv ℝ g p (EuclideanSpace.single j 1)) unitCell :=
    integrableOn_cell_of_continuous (hf.1.continuous.mul hdg)
  rw [integral_add hi1 hi2] at h0
  linarith

end Superexponential.Ambrosio.Mollify
