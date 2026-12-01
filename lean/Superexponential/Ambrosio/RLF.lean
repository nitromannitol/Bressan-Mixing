import Superexponential.Ambrosio.Statements

/-!
# Regular Lagrangian flows: trajectories avoid null sets, and solve the ODE almost everywhere

Two facts about a regular Lagrangian flow `X` of a bounded field (General B's
`IsRegularLagrangianFlow`), used to prove uniqueness for the field of a turn:

* `IsRegularLagrangianFlow.ae_avoid`: for every null set `N`, almost every trajectory spends zero
  time in `N` (Ambrosio 2004, (6.2)); this is where the regularity (bounded compression) of the
  flow is used, through Fubini's theorem.
* `IsRegularLagrangianFlow.ae_hasDerivAt`: almost every trajectory has derivative `v(X(t, x))` at
  almost every time (Lebesgue's differentiation theorem).

And an elementary fact: a function that is Lipschitz on `[0, 1]` with derivative zero almost
everywhere takes the same value at `0` and `1` (`eq_of_ae_hasDerivAt_zero`).
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace Superexponential.Ambrosio

/-- The clamp of a time to `[0, 1]`. -/
def clampTime (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clampTime_mem (t : ℝ) : clampTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampTime_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampTime t = t := by
  simp [clampTime, ht.1, ht.2]

theorem continuous_clampTime : Continuous clampTime :=
  continuous_const.max (continuous_const.min continuous_id)

end Superexponential.Ambrosio

namespace Superexponential.IsRegularLagrangianFlow

open Superexponential.Ambrosio

variable {v : Plane → Plane} {X : ℝ → Plane → Plane}

/-- The flow, with time clamped to `[0, 1]`, is jointly measurable. -/
theorem measurable_clampTime (hX : IsRegularLagrangianFlow v X) :
    Measurable (fun q : ℝ × Plane => X (clampTime q.1) q.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun t x => X (clampTime t) x)
    (fun x => (hX.continuousOn x).comp_continuous continuous_clampTime clampTime_mem)
    (fun t => hX.measurable _ (clampTime_mem t))
  exact h

/-- **Trajectories avoid null sets** (Ambrosio's (6.2)): for every null set `N`, almost every
trajectory of a regular Lagrangian flow spends zero time in `N`. -/
theorem ae_avoid_null (hX : IsRegularLagrangianFlow v X) {N : Set Plane} (hN : volume N = 0) :
    ∀ᵐ x, volume {t | t ∈ Icc (0 : ℝ) 1 ∧ X t x ∈ N} = 0 := by
  -- reduce to a measurable null set
  set N' := toMeasurable volume N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  suffices h : ∀ᵐ x, volume {t | t ∈ Icc (0 : ℝ) 1 ∧ X t x ∈ N'} = 0 by
    filter_upwards [h] with x hx
    refine measure_mono_null ?_ hx
    intro t ht
    exact ⟨ht.1, subset_toMeasurable _ _ ht.2⟩
  obtain ⟨A, C, -, hAm, hAU, hC, hpush⟩ := hX.regular
  set S : Set (ℝ × Plane) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ X (clampTime q.1) q.2 ∈ N'} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter (hX.measurable_clampTime hN'm)
  have key : ∀ h, ∀ᵐ x ∂(volume.restrict (A h)),
      volume {t | t ∈ Icc (0 : ℝ) 1 ∧ X t x ∈ N'} = 0 := by
    intro h
    -- Tonelli: integrate first in `x`, then in `t`
    have hslice : ∀ t, (volume.restrict (A h)) (Prod.mk t ⁻¹' S) = 0 := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · have : Prod.mk t ⁻¹' S = X t ⁻¹' N' := by
          ext x
          simp only [hS, mem_preimage, mem_setOf_eq, clampTime_of_mem ht]
          exact ⟨fun h' => h'.2, fun h' => ⟨ht, h'⟩⟩
        rw [this, ← Measure.map_apply (hX.measurable t ht) hN'm]
        exact le_antisymm ((hpush h t ht N').trans (by simp [hN'0])) bot_le
      · have : Prod.mk t ⁻¹' S = ∅ := by
          ext x
          simp only [hS, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h' => absurd h' ht
        rw [this, measure_empty]
    have hprod : (volume.prod (volume.restrict (A h))) S = 0 := by
      rw [Measure.prod_apply hSm]
      simp [hslice]
    rw [Measure.prod_apply_symm hSm] at hprod
    have hmeas : Measurable fun x => volume ((fun t => (t, x)) ⁻¹' S) :=
      measurable_measure_prodMk_right hSm
    filter_upwards [(lintegral_eq_zero_iff hmeas).mp hprod] with x hx
    have : (fun t => (t, x)) ⁻¹' S = {t | t ∈ Icc (0 : ℝ) 1 ∧ X t x ∈ N'} := by
      ext t
      simp only [hS, mem_preimage, mem_setOf_eq]
      constructor
      · rintro ⟨ht, h'⟩; exact ⟨ht, clampTime_of_mem ht ▸ h'⟩
      · rintro ⟨ht, h'⟩; exact ⟨ht, (clampTime_of_mem ht).symm ▸ h'⟩
    rw [← this]; exact hx
  have key' : ∀ h, ∀ᵐ x, x ∈ A h → volume {t | t ∈ Icc (0 : ℝ) 1 ∧ X t x ∈ N'} = 0 :=
    fun h => (ae_restrict_iff' (hAm h)).mp (key h)
  filter_upwards [ae_all_iff.mpr key'] with x hx
  have hxU : x ∈ ⋃ h, A h := hAU ▸ mem_univ x
  obtain ⟨h, hxh⟩ := mem_iUnion.mp hxU
  exact hx h hxh

/-- **Almost every trajectory solves the ODE at almost every time.** -/
theorem ae_hasDerivAt_traj (hX : IsRegularLagrangianFlow v X) :
    ∀ᵐ x, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun s => X s x) (v (X t x)) t := by
  filter_upwards [hX.solves] with x hx
  have hint : IntervalIntegrable (fun τ => v (X τ x)) volume 0 1 :=
    (hx 1 ⟨zero_le_one, le_rfl⟩).1
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht htI
  have hd := ht (Ioo_subset_Icc_self htI |> fun h => by rwa [uIcc_of_le zero_le_one]) 0
    (by simp)
  have heq : (fun s => X s x) =ᶠ[nhds t] fun s => x + ∫ τ in (0 : ℝ)..s, v (X τ x) := by
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    exact (hx s (Ioo_subset_Icc_self hs)).2
  exact (hd.const_add x).congr_of_eventuallyEq heq

end Superexponential.IsRegularLagrangianFlow

namespace Superexponential.Ambrosio

/-- A real function that is Lipschitz on `[0, 1]` with derivative zero at almost every time takes
the same value at `0` and `1`. -/
theorem eq_of_ae_hasDerivAt_zero {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc 0 1))
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt f 0 t) : f 1 = f 0 := by
  have hac : AbsolutelyContinuousOnInterval f 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le zero_le_one])
  have h := hac.integral_deriv_eq_sub
  have h0 : ∫ x in (0 : ℝ)..1, deriv f x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hd, hne] with t ht ht1 htI
    exact (ht ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩).deriv
  linarith

/-- The complex version of `eq_of_ae_hasDerivAt_zero`. -/
theorem eq_of_ae_hasDerivAt_zero_complex {f : ℝ → ℂ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 1))
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt f 0 t) : f 1 = f 0 := by
  have hre : LipschitzOnWith (‖Complex.reCLM‖₊ * K) (fun t => (f t).re) (Icc 0 1) :=
    Complex.reCLM.lipschitz.comp_lipschitzOnWith hf
  have him : LipschitzOnWith (‖Complex.imCLM‖₊ * K) (fun t => (f t).im) (Icc 0 1) :=
    Complex.imCLM.lipschitz.comp_lipschitzOnWith hf
  apply Complex.ext
  · refine eq_of_ae_hasDerivAt_zero hre ?_
    filter_upwards [hd] with t ht htI
    have h1 : HasFDerivAt (fun t => (f t).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (0 : ℂ))) t :=
      Complex.reCLM.hasFDerivAt.comp t (ht htI).hasFDerivAt
    have h2 := h1.hasDerivAt
    simpa using h2
  · refine eq_of_ae_hasDerivAt_zero him ?_
    filter_upwards [hd] with t ht htI
    have h1 : HasFDerivAt (fun t => (f t).im)
        (Complex.imCLM.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (0 : ℂ))) t :=
      Complex.imCLM.hasFDerivAt.comp t (ht htI).hasFDerivAt
    have h2 := h1.hasDerivAt
    simpa using h2

end Superexponential.Ambrosio
