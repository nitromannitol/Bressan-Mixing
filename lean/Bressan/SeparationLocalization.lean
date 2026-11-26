import Bressan.PlaneODE
import Bressan.SeparationReversal
import Bressan.FlowDivergence
import Bressan.SmallRadii
import Bressan.SeparationCutoff

/-! # Localization and dilation of the reversed flow

Section 3, Steps 1, 3 and 4 of the paper on Conjecture 2. A divergence-free periodic field `u` has a
stream function `ψ` with `∇^⊥ψ = u` and `ψ(t,0) = 0`, which need not be periodic. For a smooth
compactly supported cutoff `χ` equal to one on a neighbourhood of the box that contains the relevant
trajectories, the field `∇^⊥(χψ)` agrees with `u` there, has speed at most a constant times that of
`u`, and has cost at most a constant times the cost of `u` on the torus plus its speed. A dilation
by `λ` multiplies the speed by `λ` and the cost by `λ²`. A vertical line cuts an open set into a
part of any prescribed smaller area. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal Topology
namespace Bressan.Separation
open Bressan.Repair Bressan.Separation.Localize

/-- The cost of a smooth field as an iterated lower integral over `[0,1]` and the unit cell. -/
private theorem cost_lintegral {u : ℝ → Plane → Plane} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ∫⁻ t in Icc (0:ℝ) 1, ∫⁻ p in unitCell, ENNReal.ofReal (gradientSize (fderiv ℝ (u t) p)) =
      ENNReal.ofReal (∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (u t) p)) := by
  set G : ℝ × Plane → ℝ := fun z => gradientSize (fderiv ℝ (u z.1) z.2) with hG
  have hDu : Continuous (fun z : ℝ × Plane => fderiv ℝ (u z.1) z.2) :=
    (ContDiff.fderiv (n := 0) (f := fun (z : ℝ × Plane) (y : Plane) => u z.1 y)
      (g := fun z => z.2) (hu.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd (by simp)).continuous
  have hgs : Continuous gradientSize := by
    unfold gradientSize
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    exact ((ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i 1)).continuous.norm).pow 2
  have hGc : Continuous G := hgs.comp hDu
  have cellBall : unitCell ⊆ Metric.closedBall (0:Plane) 2 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := hp 0
    have h1 := hp 1
    refine (norm_le_abs_coords p).trans ?_
    rw [abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    linarith [h0.2, h1.2]
  have cellFin : volume unitCell < ⊤ :=
    (measure_mono cellBall).trans_lt measure_closedBall_lt_top
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:Plane) 2)).exists_bound_of_continuousOn hGc.continuousOn
  have inner : ∀ t, ∫⁻ p in unitCell, ENNReal.ofReal (G (t, p)) =
      ENNReal.ofReal (∫ p in unitCell, G (t, p)) := by
    intro t
    have hint : IntegrableOn (fun p => G (t, p)) unitCell :=
      ((hGc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:Plane) 2)).mono_set cellBall
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun p => gradientSize_nonneg _)).symm
  change ∫⁻ t in Icc (0:ℝ) 1, ∫⁻ p in unitCell, ENNReal.ofReal (G (t, p)) =
    ENNReal.ofReal (∫ t in (0:ℝ)..1, ∫ p in unitCell, G (t, p))
  simp_rw [inner]
  have hF_meas : StronglyMeasurable (fun t => ∫ p in unitCell, G (t, p)) :=
    hGc.stronglyMeasurable.integral_prod_right'
  have hF_int : IntegrableOn (fun t => ∫ p in unitCell, G (t, p)) (Ioc 0 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hF_meas.aestronglyMeasurable
      (M * volume.real unitCell) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    exact norm_setIntegral_le_of_norm_le_const cellFin fun p hp =>
      hM (t, p) ⟨⟨ht.1.le, ht.2⟩, cellBall hp⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hF_int
    (ae_of_all _ fun t => integral_nonneg fun p => gradientSize_nonneg _)]
  exact (setLIntegral_congr Ioc_ae_eq_Icc).symm

/-- The localization of a periodic divergence-free field by a cutoff of its stream function. -/
theorem localization : ∃ C₀ > (0:ℝ), ∀ u : ℝ → Plane → Plane,
    ContDiff ℝ ∞ (Function.uncurry u) → (∀ t p k, u t (p + lattice k) = u t p) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (u t) p = 0) →
    ∀ V : ℝ, (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖u t p‖ ≤ V) →
    ∃ w : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry w) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ box 2, w t p = u t p) ∧
      (∀ t p, p ∉ box 4 → w t p = 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (w t) p = 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖w t p‖ ≤ C₀ * V) ∧
      totalVariation 1 w ≤ ENNReal.ofReal
        (C₀ * ((∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (u t) p)) + V)) := by
  -- Bounds for the cutoff `χ`, its rotated gradient `∇^⊥χ` and their differentials on the box.
  have bound : ∀ {E : Type} [NormedAddCommGroup E] {f : Plane → E}, Continuous f →
      ∃ K, 0 ≤ K ∧ ∀ p ∈ box 4, ‖f p‖ ≤ K := by
    intro E _ f hf
    obtain ⟨K, hK⟩ := (box_compact 4).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max K 0, le_max_right _ _, fun p hp => (hK p hp).trans (le_max_left _ _)⟩
  obtain ⟨K₁, K₁0, hK₁⟩ := bound cutoff_smooth.continuous
  obtain ⟨K₂, K₂0, hK₂⟩ := bound (cutoff_smooth.continuous_fderiv (by simp))
  obtain ⟨K₃, K₃0, hK₃⟩ := bound cutoffPerp_smooth.continuous
  obtain ⟨K₄, K₄0, hK₄⟩ := bound (cutoffPerp_smooth.continuous_fderiv (by simp))
  set K := K₁ + K₂ + K₃ + K₄ with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨2432 * K + 1, by positivity, fun u hu hper hdiv V hV => ?_⟩
  have V0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 ⟨le_rfl, zero_le_one⟩ 0)
  set ψ := streamFunction u with hψ
  have hψs : ContDiff ℝ ∞ (Function.uncurry ψ) := streamFunction_smooth hu
  have hut : ∀ t, ContDiff ℝ ∞ (u t) := fun t => hu.comp (contDiff_const.prodMk contDiff_id)
  -- The field `w = χ u + ψ ∇^⊥χ`, which equals `∇^⊥(χψ)` when `∇^⊥ψ = u`.
  set w : ℝ → Plane → Plane := fun t p => cutoff p • u t p + ψ t p • cutoffPerp p with hw
  set Lψ : ℝ → Plane → (Plane →L[ℝ] ℝ) := fun t p => u t p 1 • coordCLM 0 - u t p 0 • coordCLM 1
    with hLψ
  have hDw : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, HasFDerivAt (w t)
      ((cutoff p • fderiv ℝ (u t) p + (fderiv ℝ cutoff p).smulRight (u t p)) +
        (ψ t p • fderiv ℝ cutoffPerp p + (Lψ t p).smulRight (cutoffPerp p))) p := by
    intro t ht p
    have h1 := (cutoff_hasFDerivAt p).smul ((hut t).differentiable (by simp) p).hasFDerivAt
    have h2 := (streamFunction_hasFDerivAt hu (hdiv t ht) p).smul (cutoffPerp_hasFDerivAt p)
    exact h1.add h2
  have off : ∀ t p, p ∉ box 4 → w t p = 0 := by
    intro t p hp
    obtain ⟨h1, h2⟩ := cutoff_off_box hp
    simp [hw, h1, h2]
  have hDoff : ∀ t p, p ∉ box 4 → fderiv ℝ (w t) p = 0 := by
    intro t p hp
    have : w t =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(box_closed 4).isOpen_compl.mem_nhds hp] with q hq using off t q hq
    rw [this.fderiv_eq, fderiv_const_apply]
  have hψb : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ box 4, |ψ t p| ≤ 16 * V := by
    intro t ht p hp
    refine (streamFunction_bound (hV t ht) p).trans ?_
    nlinarith [norm_le_of_mem_box hp]
  refine ⟨w, ?_, ?_, off, ?_, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun z : ℝ × Plane =>
      cutoff z.2 • Function.uncurry u z + Function.uncurry ψ z • cutoffPerp z.2)
    exact ((cutoff_smooth.comp contDiff_snd).smul hu).add
      (hψs.smul (cutoffPerp_smooth.comp contDiff_snd))
  · intro t _ p hp
    obtain ⟨h1, h2⟩ := cutoff_box_two hp
    simp [hw, h1, h2]
  · intro t ht p
    rw [divergence_eq, (hDw t ht p).fderiv]
    have du := hdiv t ht p
    rw [divergence_eq] at du
    have dg := cutoffPerp_divergence p
    obtain ⟨g0, g1⟩ := cutoffPerp_apply p
    simp [hLψ, fderiv_cutoff_apply, g0, g1]
    linear_combination cutoff p * du + ψ t p * dg
  · intro t ht p
    by_cases hp : p ∈ box 4
    · have c1 : |cutoff p| ≤ K := by
        have := hK₁ p hp; rw [Real.norm_eq_abs] at this; linarith
      have c3 : ‖cutoffPerp p‖ ≤ K := by have := hK₃ p hp; linarith
      calc ‖w t p‖ ≤ ‖cutoff p • u t p‖ + ‖ψ t p • cutoffPerp p‖ := norm_add_le _ _
        _ = |cutoff p| * ‖u t p‖ + |ψ t p| * ‖cutoffPerp p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ K * V + (16 * V) * K := by
          gcongr
          · exact hV t ht p
          · exact hψb t ht p hp
        _ ≤ (2432 * K + 1) * V := by nlinarith
    · rw [off t p hp, norm_zero]; positivity
  · -- The cost.
    set G : ℝ → Plane → ℝ≥0∞ := fun t p => ENNReal.ofReal (gradientSize (fderiv ℝ (u t) p))
      with hG
    have pw : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ENNReal.ofReal (frobenius (fderiv ℝ (w t) p)) ≤
        (box 4).indicator (fun p => ENNReal.ofReal (4 * K) * G t p +
          ENNReal.ofReal (38 * K * V)) p := by
      intro t ht p
      by_cases hp : p ∈ box 4
      · have K4 : 0 ≤ 4 * K := by linarith
        rw [indicator_of_mem hp, hG, ← ENNReal.ofReal_mul K4,
          ← ENNReal.ofReal_add (mul_nonneg K4 (gradientSize_nonneg _)) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [(hDw t ht p).fderiv]
        refine (frobenius_le _).trans ?_
        have hDu := norm_le_gradientSize (fderiv ℝ (u t) p)
        have c1 : |cutoff p| ≤ K := by
          have := hK₁ p hp; rw [Real.norm_eq_abs] at this; linarith
        have c2 : ‖fderiv ℝ cutoff p‖ ≤ K := by have := hK₂ p hp; linarith
        have c3 : ‖cutoffPerp p‖ ≤ K := by have := hK₃ p hp; linarith
        have c4 : ‖fderiv ℝ cutoffPerp p‖ ≤ K := by have := hK₄ p hp; linarith
        have hL : ‖Lψ t p‖ ≤ 2 * V := by
          have a0 := (coord_le_norm (u t p) 0).trans (hV t ht p)
          have a1 := (coord_le_norm (u t p) 1).trans (hV t ht p)
          calc ‖Lψ t p‖ ≤ ‖u t p 1 • coordCLM 0‖ + ‖u t p 0 • coordCLM 1‖ := norm_sub_le _ _
            _ ≤ |u t p 1| * 1 + |u t p 0| * 1 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              gcongr
              · exact coordCLM_norm_le 0
              · exact coordCLM_norm_le 1
            _ ≤ 2 * V := by linarith
        have hu' := hV t ht p
        have hψ' := hψb t ht p hp
        calc 2 * ‖(cutoff p • fderiv ℝ (u t) p + (fderiv ℝ cutoff p).smulRight (u t p)) +
              (ψ t p • fderiv ℝ cutoffPerp p + (Lψ t p).smulRight (cutoffPerp p))‖
            ≤ 2 * ((|cutoff p| * ‖fderiv ℝ (u t) p‖ + ‖fderiv ℝ cutoff p‖ * ‖u t p‖) +
              (|ψ t p| * ‖fderiv ℝ cutoffPerp p‖ + ‖Lψ t p‖ * ‖cutoffPerp p‖)) := by
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (le_of_eq ?_))
                ((norm_add_le _ _).trans (le_of_eq ?_)))
              · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
              · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
          _ ≤ 2 * ((K * (2 * gradientSize (fderiv ℝ (u t) p)) + K * V) +
              (16 * V * K + 2 * V * K)) := by
              gcongr
          _ = 4 * K * gradientSize (fderiv ℝ (u t) p) + 38 * K * V := by ring
      · rw [indicator_of_notMem hp, hDoff t p hp]
        simp [frobenius]
    have hmeasbox : MeasurableSet (box 4) := (box_closed 4).measurableSet
    have vol4 : volume (box 4) = ENNReal.ofReal 64 := by
      rw [box_volume (by norm_num)]; norm_num
    have perG : ∀ t p k, G t (p + lattice k) = G t p := by
      intro t p k
      have e : fderiv ℝ (u t) (p + lattice k) = fderiv ℝ (u t) p := by
        have : (fun q => u t (q + lattice k)) = u t := funext fun q => hper t q k
        rw [← fderiv_comp_add_right, this]
      simp only [hG, e]
    have inner : ∀ t ∈ Icc (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (frobenius (fderiv ℝ (w t) p)) ≤
        ENNReal.ofReal (4 * K) * (81 * ∫⁻ p in unitCell, G t p) +
          ENNReal.ofReal (38 * K * V) * ENNReal.ofReal 64 := by
      intro t ht
      calc ∫⁻ p, ENNReal.ofReal (frobenius (fderiv ℝ (w t) p))
          ≤ ∫⁻ p, (box 4).indicator (fun p => ENNReal.ofReal (4 * K) * G t p +
              ENNReal.ofReal (38 * K * V)) p := lintegral_mono (pw t ht)
        _ = ∫⁻ p in box 4, (ENNReal.ofReal (4 * K) * G t p + ENNReal.ofReal (38 * K * V)) :=
            lintegral_indicator hmeasbox _
        _ = ENNReal.ofReal (4 * K) * (∫⁻ p in box 4, G t p) +
              ENNReal.ofReal (38 * K * V) * volume (box 4) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
        _ ≤ _ := by
            rw [vol4]
            gcongr
            exact lintegral_box_le (perG t)
    have I0 : 0 ≤ ∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (u t) p) :=
      intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => integral_nonneg fun p => gradientSize_nonneg _)
    set I := ∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (u t) p) with hI
    calc totalVariation 1 w
        = ∫⁻ t in Icc 0 1, ∫⁻ p, ENNReal.ofReal (frobenius (fderiv ℝ (w t) p)) := rfl
      _ ≤ ∫⁻ t in Icc 0 1, (ENNReal.ofReal (4 * K) * (81 * ∫⁻ p in unitCell, G t p) +
            ENNReal.ofReal (38 * K * V) * ENNReal.ofReal 64) :=
          setLIntegral_mono' measurableSet_Icc inner
      _ = ENNReal.ofReal (4 * K) * (81 * ∫⁻ t in Icc 0 1, ∫⁻ p in unitCell, G t p) +
            ENNReal.ofReal (38 * K * V) * ENNReal.ofReal 64 := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (by norm_num), setLIntegral_const, Real.volume_Icc, sub_zero,
            ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal (4 * K) * (81 * ENNReal.ofReal I) +
            ENNReal.ofReal (38 * K * V) * ENNReal.ofReal 64 := by
          rw [hG, cost_lintegral hu]
      _ ≤ ENNReal.ofReal ((2432 * K + 1) * (I + V)) := by
          rw [show (81:ℝ≥0∞) = ENNReal.ofReal 81 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_nonneg K0 I0, mul_nonneg K0 V0]

/-- The dilation `D(z) = λ (z - c)` conjugates a flow on the plane to the flow of
`f(t,z) = λ w(t, D⁻¹ z)`. -/
theorem dilation {w Ψ : ℝ → Plane → Plane} (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hΨ : IsFlow w Ψ) {lam : ℝ} (hlam : 0 < lam) (c : Plane) :
    ∃ F : PlaneFlow, (∀ t p, F.velocity t p = lam • w t (lam⁻¹ • p + c)) ∧
      (∀ t p, F.trajectory t p = lam • (Ψ t (lam⁻¹ • p + c) - c)) ∧
      (∀ t p, divergence (F.velocity t) p = divergence (w t) (lam⁻¹ • p + c)) ∧
      totalVariation 1 F.velocity = ENNReal.ofReal (lam ^ 2) * totalVariation 1 w := by
  have hwt : ∀ t, ContDiff ℝ ∞ (w t) := fun t => hw.comp (contDiff_const.prodMk contDiff_id)
  have hderiv : ∀ t p, fderiv ℝ (fun q => lam • w t (lam⁻¹ • q + c)) p =
      fderiv ℝ (w t) (lam⁻¹ • p + c) := by
    intro t p
    have hd : DifferentiableAt ℝ (w t) (lam⁻¹ • p + c) :=
      ((hwt t).differentiable (by simp)).differentiableAt
    have inner : HasFDerivAt (fun q : Plane => lam⁻¹ • q + c)
        (lam⁻¹ • ContinuousLinearMap.id ℝ Plane) p :=
      ((hasFDerivAt_id p).const_smul lam⁻¹).add_const c
    have h2 : HasFDerivAt (fun q => lam • w t (lam⁻¹ • q + c))
        (lam • ((fderiv ℝ (w t) (lam⁻¹ • p + c)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ Plane))) p :=
      (hd.hasFDerivAt.comp p inner).const_smul lam
    rw [h2.fderiv]
    ext v
    simp [smul_smul, mul_inv_cancel₀ hlam.ne']
  -- Change of variables for `x ↦ λ⁻¹ x + c`, whose Jacobian is `λ⁻²`.
  have change : ∀ H : Plane → ℝ≥0∞,
      ∫⁻ x, H (lam⁻¹ • x + c) = ENNReal.ofReal (lam ^ 2) * ∫⁻ y, H y := by
    intro H
    have e := lintegral_map_equiv (fun y => H (y + c))
      (MeasurableEquiv.smul₀ lam⁻¹ (inv_ne_zero hlam.ne') : Plane ≃ᵐ Plane) (μ := volume)
    simp only [MeasurableEquiv.coe_smul₀] at e
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hlam.ne'), lintegral_smul_measure,
      lintegral_add_right_eq_self (fun y => H y) c, smul_eq_mul] at e
    rw [← e, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (by positivity)]
  refine ⟨{ velocity := fun t p => lam • w t (lam⁻¹ • p + c)
            trajectory := fun t p => lam • (Ψ t (lam⁻¹ • p + c) - c)
            smooth := ?_
            initial := ?_
            solves := ?_ }, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun q : ℝ × Plane => lam • Function.uncurry w (q.1, lam⁻¹ • q.2 + c))
    exact (hw.comp (contDiff_fst.prodMk ((contDiff_snd.const_smul lam⁻¹).add contDiff_const))).const_smul lam
  · intro p
    simp [hΨ.1, smul_smul, mul_inv_cancel₀ hlam.ne']
  · intro p t ht
    have h : HasDerivWithinAt (fun s => lam • (Ψ s (lam⁻¹ • p + c) - c))
        (lam • w t (Ψ t (lam⁻¹ • p + c))) (Icc 0 1) t :=
      ((hΨ.2 (lam⁻¹ • p + c) t ht).sub_const c).const_smul lam
    beta_reduce
    refine h.congr_deriv ?_
    simp [smul_smul, inv_mul_cancel₀ hlam.ne']
  · intro t p
    show divergence (fun q => lam • w t (lam⁻¹ • q + c)) p = _
    rw [divergence, divergence, hderiv]
  · show (∫⁻ t in Icc 0 1, ∫⁻ x, ENNReal.ofReal
        (frobenius (fderiv ℝ (fun q => lam • w t (lam⁻¹ • q + c)) x))) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ t in Icc 0 1, ∫⁻ x, ENNReal.ofReal (frobenius (fderiv ℝ (w t) x))
    simp_rw [hderiv]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    exact change (fun y => ENNReal.ofReal (frobenius (fderiv ℝ (w t) y)))

/-- The area of the part of a bounded measurable set to the left of a vertical line varies
continuously with the line, so some line cuts off a prescribed smaller area. -/
theorem vertical_cut {S : Set Plane} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {m : ℝ}
    (hm : 0 ≤ m) (hmS : ENNReal.ofReal m ≤ volume S) :
    ∃ x : ℝ, volume (S ∩ {p | p 0 < x}) = ENNReal.ofReal m := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall 0
  set R := max R₀ 0 with hR
  have R0 : 0 ≤ R := le_max_right _ _
  have coord : ∀ p ∈ S, ∀ i, |p i| ≤ R := by
    intro p hp i
    have h1 : ‖p‖ ≤ R₀ := by simpa using hR₀ hp
    have h2 : |p i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
    exact h2.trans (h1.trans (le_max_left _ _))
  have fin : volume S ≠ ⊤ := hb.measure_lt_top.ne
  have finx : ∀ x, volume (S ∩ {p : Plane | p 0 < x}) ≠ ⊤ :=
    fun x => ne_top_of_le_ne_top fin (measure_mono inter_subset_left)
  set g : ℝ → ℝ := fun x => volume.real (S ∩ {p | p 0 < x}) with hg
  have pair : MeasurePreserving (fun p : Plane => (p 0, p 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  -- The part of `S` in a vertical slab has area at most the width of the slab times `2R`.
  have slab : ∀ x y, x ≤ y → volume (S ∩ {p | p 0 < y}) ≤
      volume (S ∩ {p | p 0 < x}) + ENNReal.ofReal ((y - x) * (2 * R)) := by
    intro x y hxy
    have sub : S ∩ {p | p 0 < y} ⊆ (S ∩ {p | p 0 < x}) ∪
        ((fun p : Plane => (p 0, p 1)) ⁻¹' (Ico x y ×ˢ Icc (-R) R)) := by
      rintro p ⟨hp, hpy⟩
      by_cases hpx : p 0 < x
      · exact Or.inl ⟨hp, hpx⟩
      · right
        have := abs_le.mp (coord p hp 1)
        exact ⟨⟨le_of_not_gt hpx, hpy⟩, this.1, this.2⟩
    refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    rw [pair.measure_preimage (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    apply le_of_eq; congr 1; ring
  have step : ∀ x y, x ≤ y → g y - g x ≤ (y - x) * (2 * R) ∧ g x ≤ g y := by
    intro x y hxy
    constructor
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finx x, ENNReal.ofReal_ne_top⟩)
        (slab x y hxy)
      rw [ENNReal.toReal_add (finx x) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))] at h
      simp only [hg, measureReal_def]
      linarith
    · exact measureReal_mono (inter_subset_inter_right _ fun p (hp : p 0 < x) =>
        (show p 0 < y from hp.trans_le hxy)) (finx y)
  have gcont : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * R)) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · obtain ⟨a, b⟩ := step x y hxy
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · obtain ⟨a, b⟩ := step y x hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have ga : g (-R-1) = 0 := by
    have : S ∩ {p : Plane | p 0 < -R-1} = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hp
      linarith [(abs_le.mp (coord p hp 0)).1]
    simp [hg, this]
  have gb : g (R+1) = volume.real S := by
    have : S ∩ {p : Plane | p 0 < R+1} = S := by
      refine inter_eq_left.mpr fun p hp => ?_
      show p 0 < R + 1
      linarith [(abs_le.mp (coord p hp 0)).2]
    simp [hg, this]
  have mle : m ≤ volume.real S := (ENNReal.ofReal_le_iff_le_toReal fin).mp hmS
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -R-1 ≤ R+1 by linarith) gcont.continuousOn
    (show m ∈ Icc (g (-R-1)) (g (R+1)) from ⟨ga ▸ hm, gb ▸ mle⟩)
  refine ⟨x, ?_⟩
  rw [← hx, hg]
  exact (ENNReal.ofReal_toReal (finx x)).symm

/-- A vertical line has area zero. -/
theorem volume_vertical_line (x : ℝ) : volume {p : Plane | p 0 = x} = 0 := by
  have pair : MeasurePreserving (fun p : Plane => (p 0, p 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have : {p : Plane | p 0 = x} = (fun p : Plane => (p 0, p 1)) ⁻¹' ({x} ×ˢ univ) := by
    ext p; simp
  rw [this, pair.measure_preimage ((measurableSet_singleton x).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- An open set of area greater than `m` contains a compact set of area exactly `m`: by inner
regularity it contains a compact set of area greater than `m`, and a closed half-plane cuts this
set into a compact set of area `m`. -/
theorem compact_cut {S : Set Plane} (hS : IsOpen S) {m : ℝ} (hm : 0 ≤ m)
    (hmS : ENNReal.ofReal m < volume S) :
    ∃ K ⊆ S, IsCompact K ∧ volume K = ENNReal.ofReal m := by
  obtain ⟨K₀, hK₀S, hK₀, hlt⟩ := hS.exists_lt_isCompact hmS
  obtain ⟨x, hx⟩ := vertical_cut hK₀.measurableSet hK₀.isBounded hm hlt.le
  refine ⟨K₀ ∩ {p | p 0 ≤ x}, inter_subset_left.trans hK₀S,
    hK₀.inter_right (isClosed_le (by fun_prop) continuous_const), le_antisymm ?_ ?_⟩
  · have sub : K₀ ∩ {p : Plane | p 0 ≤ x} ⊆ (K₀ ∩ {p | p 0 < x}) ∪ {p : Plane | p 0 = x} := by
      rintro p ⟨hp, hle⟩
      rcases lt_or_eq_of_le (show p 0 ≤ x from hle) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr h
    calc volume (K₀ ∩ {p : Plane | p 0 ≤ x})
        ≤ volume ((K₀ ∩ {p | p 0 < x}) ∪ {p : Plane | p 0 = x}) := measure_mono sub
      _ ≤ volume (K₀ ∩ {p | p 0 < x}) + volume {p : Plane | p 0 = x} := measure_union_le _ _
      _ = ENNReal.ofReal m := by rw [volume_vertical_line, add_zero, hx]
  · rw [← hx]
    exact measure_mono (inter_subset_inter_right _ fun p (hp : p 0 < x) => le_of_lt hp)

/-- The choice of `n`: a multiple of four, at least eight and at least `N₀`, with
`n^{-n} ≤ ε/128` and `n ≤ C₁ L / log L`, where `L = log (1/ε)`, for every small `ε`. -/
theorem parameters : ∃ C₁ > (0:ℝ), ∀ N₀ : ℝ, ∃ ε₁ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₁, ∃ n : ℕ,
    4 ∣ n ∧ 8 ≤ n ∧ N₀ ≤ n ∧ 1 / ((n^n:ℕ):ℝ) ≤ ε / 128 ∧
      (n:ℝ) ≤ C₁ * Real.log (1/ε) / Real.log (Real.log (1/ε)) := by
  refine ⟨32, by norm_num, fun N₀ => ?_⟩
  set T := max (N₀^2) 128 with hT
  refine ⟨Real.exp (-T), Real.exp_pos _, fun ε hε => ?_⟩
  have hεpos := hε.1
  set L := Real.log (1/ε) with hL
  have LT : T < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by positivity), lt_one_div (Real.exp_pos _) hεpos,
      one_div, ← Real.exp_neg]
    exact hε.2
  have L128 : 128 ≤ L := le_trans (le_max_right _ _) LT.le
  have LN : N₀^2 ≤ L := le_trans (le_max_left _ _) LT.le
  have hε' : 0 < ε/128 := by positivity
  have l128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  have l128' : Real.log 128 ≤ 127 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num); linarith
  have hL₁ : Real.log (1/(ε/128)) = L + Real.log 128 := by
    rw [hL, show 1/(ε/128) = 128 * (1/ε) by field_simp,
      Real.log_mul (by norm_num) (by positivity), add_comm]
  set L₁ := Real.log (1/(ε/128)) with hL₁def
  have L₁4 : 4 ≤ L₁ := by linarith
  obtain ⟨d4, n8, nup, nsqrt, -⟩ := SmallRadii.order_bounds L₁4
  have mesh := SmallRadii.mesh_le hε' L₁4
  set n := SmallRadii.order L₁ with hn
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨n, d4, n8, ?_, ?_, ?_⟩
  · calc N₀ ≤ |N₀| := le_abs_self _
      _ = Real.sqrt (N₀^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt L₁ := Real.sqrt_le_sqrt (by linarith)
      _ ≤ n := nsqrt
  · push_cast
    refine mesh.trans ?_
    rw [div_le_iff₀ npos]
    nlinarith
  · have logL : 0 < Real.log L := Real.log_pos (by linarith)
    have logle : Real.log L ≤ Real.log L₁ := Real.log_le_log (by linarith) (by linarith)
    refine nup.trans ?_
    exact div_le_div₀ (by positivity) (by linarith) logL logle

/-- The odd multiples of `h/2` are spaced by `h`, so one of them lies in `[ε/64, ε/32]`. -/
theorem odd_multiple {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (small : h ≤ ε / 128) :
    ∃ j : ℤ, (2*j+1) * h / 2 ∈ Icc (ε/64) (ε/32) := by
  set x := ε / (64 * h) with hx
  have key : x * h = ε / 64 := by rw [hx]; field_simp
  refine ⟨⌈x - 1/2⌉, ?_, ?_⟩
  · have h1 := Int.le_ceil (x - 1/2)
    have := mul_le_mul_of_nonneg_right (show x ≤ (⌈x - 1/2⌉:ℝ) + 1/2 by linarith) hh.le
    rw [show (2*(⌈x - 1/2⌉:ℝ)+1)*h/2 = ((⌈x - 1/2⌉:ℝ)+1/2)*h by ring]
    linarith
  · have h1 := Int.ceil_lt_add_one (x - 1/2)
    have := mul_le_mul_of_nonneg_right (show (⌈x - 1/2⌉:ℝ) + 1/2 ≤ x + 1 by linarith) hh.le
    rw [show (2*(⌈x - 1/2⌉:ℝ)+1)*h/2 = ((⌈x - 1/2⌉:ℝ)+1/2)*h by ring]
    nlinarith

/-- The cost on the torus of the time reversal of a flow is its cost. -/
theorem reversed_cost (X : IncompressibleFlow) :
    (∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (reversed X t) p)) = cost X := by
  have h : ∀ t p, gradientSize (fderiv ℝ (reversed X t) p) =
      gradientSize (fderiv ℝ (X.velocity (1 - t)) p) := by
    intro t p
    have : reversed X t = fun q => -X.velocity (1 - t) q := rfl
    rw [this, fderiv_fun_neg]
    simp [gradientSize]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t => ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)) 1]
  simp [cost]

/-- The time reversal of a flow with Jacobian one is divergence-free for `0 ≤ t ≤ 1`. -/
theorem reversed_divergence (X : IncompressibleFlow) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (reversed X t) p = 0 := by
  intro t ht p
  have : reversed X t = fun q => -X.velocity (1 - t) q := rfl
  have h := X.divergence_free (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ p
  rw [divergence] at h
  rw [divergence, this, fderiv_fun_neg, ContinuousLinearMap.toLinearMap_neg, map_neg, h, neg_zero]

end Bressan.Separation
