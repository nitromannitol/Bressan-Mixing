import Bressan.TurnsPairsWeakCount

/-! # Steps 3 and 4 of the proof of Lemma 4 of the paper *Mixing by turns and shears*

Step 3: for every `λ > 0`, the integral over `z` of the number of consecutive elements `a₁ < a₃` of
`{0} ∪ Λ(z) ∪ {N + 1}` with `ω*(a₁, a₃; x(z_{a₁})) > λ` is at most `(1 + 3L) σ / λ`. For a fixed arc
`Γ`, the steps `k` at which `⌊ω(0, k; Γ) / (λ |Γ|)⌋` increases are at most
`ω(0, N + 1; Γ) / (λ |Γ|)` in number, one of them lies strictly inside every interval with
`ω(a₁, a₃; Γ) > λ |Γ|`, and the points `z` with `x(z_k) ∈ Γ` have area at most `|Γ|`; summing over
the arcs of `𝒟`, which consists of the circle and fewer than `3L` partitions of it, gives the bound
(`PairsWeak.lintegral_card_omegaStar_gt_le`).

Step 4: the number of terms of `Ω(z)` has integral at most `1 + ρ`, and writing
`log (1 + 4y) = ∫₀^y 4 (1 + 4λ)⁻¹ dλ` gives `∫ Ω ≤ (1 + ρ) (1 + log (1 + 4 λ₀))` with
`λ₀ = (1 + 3L) σ / (1 + ρ)`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Bressan.Turns.PairsWeak

theorem continuousOn_weight : ContinuousOn (fun t : ℝ => 4 / (1 + 4 * t)) (Ici 0) :=
  continuousOn_const.div (by fun_prop) fun t ht => by
    have : (0:ℝ) ≤ t := ht
    positivity

theorem intervalIntegrable_weight {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun t : ℝ => 4 / (1 + 4 * t)) volume 0 y :=
  (continuousOn_weight.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable

/-- `∫₀^y 4 (1 + 4t)⁻¹ dt = log (1 + 4y)` for `y ≥ 0`. -/
theorem integral_weight {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in (0:ℝ)..y, 4 / (1 + 4 * t) = Real.log (1 + 4 * y) := by
  have hderiv : ∀ t ∈ uIcc 0 y,
      HasDerivAt (fun t => Real.log (1 + 4 * t)) (4 / (1 + 4 * t)) t := by
    intro t ht
    rw [uIcc_of_le hy] at ht
    have h := ((hasDerivAt_id t).const_mul 4).const_add 1
    have h' := h.log (by simp only [id]; linarith [ht.1])
    simp only [id, mul_one] at h'
    exact h'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_weight hy)]
  simp

/-- The final computation of Step 4: if `F(λ) ≤ P` and `F(λ) ≤ A/λ` for `λ > 0`, then
`∫_0^∞ F(λ) 4 (1 + 4λ)⁻¹ dλ ≤ P (1 + log (1 + 4A/P))`. The integral is split at `λ₀ = A/P`, and
`4 (1 + 4λ)⁻¹ ≤ λ⁻¹` above `λ₀`. -/
theorem lintegral_layer_le {P A : ℝ} (hP : 0 < P) (hA : 0 ≤ A) (F : ℝ → ℝ≥0∞)
    (h1 : ∀ t, 0 < t → F t ≤ ENNReal.ofReal P) (h2 : ∀ t, 0 < t → F t ≤ ENNReal.ofReal (A / t)) :
    ∫⁻ t in Ioi 0, F t * ENNReal.ofReal (4 / (1 + 4 * t)) ≤
      ENNReal.ofReal (P * (1 + Real.log (1 + 4 * A / P))) := by
  rcases hA.eq_or_lt with hA0 | hA0
  · calc _ ≤ ∫⁻ t in Ioi (0:ℝ), (0 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioi fun t ht => by
            have := h2 t ht
            rw [← hA0, zero_div, ENNReal.ofReal_zero] at this
            rw [nonpos_iff_eq_zero.1 this, zero_mul]
      _ = 0 := by simp
      _ ≤ _ := bot_le
  set t0 := A / P with ht0
  have ht0pos : 0 < t0 := div_pos hA0 hP
  rw [← Ioc_union_Ioi_eq_Ioi ht0pos.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hI1 : ∫⁻ t in Ioc 0 t0, F t * ENNReal.ofReal (4 / (1 + 4 * t)) ≤
      ENNReal.ofReal (P * Real.log (1 + 4 * t0)) := by
    have hint : IntegrableOn (fun t : ℝ => P * (4 / (1 + 4 * t))) (Ioc 0 t0) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0pos.le).1
        (intervalIntegrable_weight ht0pos.le)).const_mul P
    calc _ ≤ ∫⁻ t in Ioc 0 t0, ENNReal.ofReal (P * (4 / (1 + 4 * t))) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht => by
            rw [ENNReal.ofReal_mul hP.le]
            exact mul_le_mul_left (h1 t ht.1) _
      _ = ENNReal.ofReal (∫ t in Ioc 0 t0, P * (4 / (1 + 4 * t))) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
            fun t ht => by
              have : (0:ℝ) < t := ht.1
              positivity)).symm
      _ = _ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le ht0pos.le,
            integral_weight ht0pos.le]
  have hI2 : ∫⁻ t in Ioi t0, F t * ENNReal.ofReal (4 / (1 + 4 * t)) ≤ ENNReal.ofReal P := by
    have hint : IntegrableOn (fun t : ℝ => A * t ^ (-2:ℝ)) (Ioi t0) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) ht0pos).const_mul A
    calc _ ≤ ∫⁻ t in Ioi t0, ENNReal.ofReal (A * t ^ (-2:ℝ)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => by
            have htpos : 0 < t := ht0pos.trans ht
            have h4 : 4 / (1 + 4 * t) ≤ 1 / t := by
              rw [div_le_div_iff₀ (by positivity) htpos]
              linarith
            calc F t * ENNReal.ofReal (4 / (1 + 4 * t))
                ≤ ENNReal.ofReal (A / t) * ENNReal.ofReal (4 / (1 + 4 * t)) :=
                  mul_le_mul_left (h2 t htpos) _
              _ = ENNReal.ofReal (A / t * (4 / (1 + 4 * t))) :=
                  (ENNReal.ofReal_mul (div_nonneg hA htpos.le)).symm
              _ ≤ ENNReal.ofReal (A * t ^ (-2:ℝ)) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  calc A / t * (4 / (1 + 4 * t)) ≤ A / t * (1 / t) :=
                        mul_le_mul_of_nonneg_left h4 (div_nonneg hA htpos.le)
                    _ = A * t ^ (-2:ℝ) := by
                        rw [Real.rpow_neg htpos.le, Real.rpow_two]
                        field_simp
      _ = ENNReal.ofReal (∫ t in Ioi t0, A * t ^ (-2:ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
            fun t ht => mul_nonneg hA (Real.rpow_nonneg (ht0pos.trans ht).le _))).symm
      _ = ENNReal.ofReal P := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht0pos]
          congr 1
          rw [show (-2:ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, ht0]
          field_simp
  calc _ ≤ ENNReal.ofReal (P * Real.log (1 + 4 * t0)) + ENNReal.ofReal P := add_le_add hI1 hI2
    _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hP.le (Real.log_nonneg (by linarith))) hP.le]
        congr 1
        rw [ht0, mul_div_assoc]
        ring

/-- `ω*` is nonnegative. -/
theorem omegaStar_nonneg (ε : ℝ) (ms : List Move) (a b : ℕ) (x : UnitAddCircle) :
    0 ≤ omegaStar ε ms a b x := by
  unfold omegaStar
  refine Finset.le_sup'_of_le _ (Finset.mem_insert_self (0, 1) _) ?_
  split_ifs
  · exact div_nonneg (omega_nonneg _ _ _ _) zero_le_one
  · exact le_rfl

end Bressan.Turns.PairsWeak

namespace Bressan.Turns

open scoped Classical in
/-- Steps 3 and 4 of the proof of Lemma 4: `Ω` is measurable and integrable, and its integral is at
most `(1 + ρ) (1 + log (1 + 4 (1 + 3L) σ / (1 + ρ)))`. -/
theorem bigOmega_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ms : List Move}
    (hv : ∀ m ∈ ms, m.Valid) :
    Measurable (bigOmega ε ms) ∧ Integrable (bigOmega ε ms) ∧
      ∫ z, bigOmega ε ms z ≤ (1 + turnCost ms) *
        (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms))) := by
  set N := ms.length with hN
  have hρ := PairsWeak.turnCost_nonneg ms
  have hσ := PairsWeak.shearCost_nonneg ms
  have hL : 0 ≤ Real.log (1/ε) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hε).2 hε1.le)
  -- `f a z` is `ω*(a, nextStep a; x(z_a))` for `a ∈ {0} ∪ Λ(z)` and `0` otherwise.
  set Y : ℕ → TwoTorus → ℝ := fun a z => omegaStar ε ms a (nextStep ms z a) (traj ms a z).1
    with hY_def
  set f : ℕ → TwoTorus → ℝ := fun a z => if a ∈ insert 0 (turnSteps ms z) then Y a z else 0
    with hf_def
  have hf0 : ∀ a z, 0 ≤ f a z := by
    intro a z
    simp only [hf_def]
    split_ifs
    · exact PairsWeak.omegaStar_nonneg _ _ _ _ _
    · exact le_rfl
  have hfm : ∀ a, Measurable (f a) := fun a =>
    Measurable.ite (PairsWeak.measurableSet_mem_insert_turnSteps hv a)
      (PairsWeak.measurable_omegaStar_nextStep ε hv a) measurable_const
  have hΩ : ∀ z, bigOmega ε ms z = ∑ a ∈ Finset.range (N + 1), Real.log (1 + 4 * f a z) := by
    intro z
    unfold bigOmega
    rw [← Finset.sum_subset (PairsWeak.turnSteps_subset ms z) (fun a _ ha => by
      simp only [hf_def, if_neg ha, mul_zero, add_zero, Real.log_one])]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [hf_def, hY_def, if_pos ha]
  have hΩm : Measurable (bigOmega ε ms) := by
    rw [show bigOmega ε ms = fun z => ∑ a ∈ Finset.range (N + 1), Real.log (1 + 4 * f a z) from
      funext hΩ]
    exact Finset.measurable_sum _ fun a _ =>
      (measurable_const.add (measurable_const.mul (hfm a))).log
  have hΩ0 : ∀ z, 0 ≤ bigOmega ε ms z := fun z => by
    rw [hΩ]
    exact Finset.sum_nonneg fun a _ => Real.log_nonneg (by linarith [hf0 a z])
  -- The layer-cake formula for each term.
  have hlayer : ∀ a, ∫⁻ z, ENNReal.ofReal (Real.log (1 + 4 * f a z)) =
      ∫⁻ t in Ioi 0, volume {z | t < f a z} * ENNReal.ofReal (4 / (1 + 4 * t)) := by
    intro a
    have := lintegral_comp_eq_lintegral_meas_lt_mul (volume : Measure TwoTorus) (f := f a)
      (g := fun t => 4 / (1 + 4 * t)) (ae_of_all _ (hf0 a)) (hfm a).aemeasurable
      (fun t ht => PairsWeak.intervalIntegrable_weight (le_of_lt ht))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        have : (0:ℝ) < t := ht
        positivity)
    rw [← this]
    refine lintegral_congr fun z => ?_
    rw [PairsWeak.integral_weight (hf0 a z)]
  have hanti : ∀ a, Antitone fun t : ℝ => volume {z | t < f a z} := fun a t t' htt' =>
    measure_mono fun z hz => lt_of_le_of_lt htt' hz
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (4 / (1 + 4 * t)) := by fun_prop
  have hlint : ∫⁻ z, ENNReal.ofReal (bigOmega ε ms z) =
      ∫⁻ t in Ioi 0, (∫⁻ z, (((Finset.range (N + 1)).filter fun a => t < f a z).card : ℝ≥0∞)) *
        ENNReal.ofReal (4 / (1 + 4 * t)) := by
    have e1 : ∀ z, ENNReal.ofReal (bigOmega ε ms z) =
        ∑ a ∈ Finset.range (N + 1), ENNReal.ofReal (Real.log (1 + 4 * f a z)) := by
      intro z
      rw [hΩ, ENNReal.ofReal_sum_of_nonneg fun a _ => Real.log_nonneg (by linarith [hf0 a z])]
    calc ∫⁻ z, ENNReal.ofReal (bigOmega ε ms z)
        = ∫⁻ z, ∑ a ∈ Finset.range (N + 1), ENNReal.ofReal (Real.log (1 + 4 * f a z)) :=
          lintegral_congr e1
      _ = ∑ a ∈ Finset.range (N + 1), ∫⁻ z, ENNReal.ofReal (Real.log (1 + 4 * f a z)) :=
          lintegral_finsetSum _ fun a _ => ENNReal.measurable_ofReal.comp
            (measurable_const.add (measurable_const.mul (hfm a))).log
      _ = ∑ a ∈ Finset.range (N + 1),
          ∫⁻ t in Ioi 0, volume {z | t < f a z} * ENNReal.ofReal (4 / (1 + 4 * t)) :=
          Finset.sum_congr rfl fun a _ => hlayer a
      _ = ∫⁻ t in Ioi 0, ∑ a ∈ Finset.range (N + 1),
          volume {z | t < f a z} * ENNReal.ofReal (4 / (1 + 4 * t)) :=
          (lintegral_finsetSum _ fun a _ => (hanti a).measurable.mul hw).symm
      _ = _ := by
          congr 1
          funext t
          rw [← Finset.sum_mul, PairsWeak.lintegral_card_filter _ _
            (fun a _ => measurableSet_lt measurable_const (hfm a))]
  -- The number of terms of `Ω(z)` has integral at most `1 + ρ`.
  have hB1 : ∀ t, 0 < t →
      ∫⁻ z, (((Finset.range (N + 1)).filter fun a => t < f a z).card : ℝ≥0∞) ≤
        ENNReal.ofReal (1 + turnCost ms) := by
    intro t ht
    calc ∫⁻ z, (((Finset.range (N + 1)).filter fun a => t < f a z).card : ℝ≥0∞)
        ≤ ∫⁻ z, (((turnSteps ms z).card : ℝ≥0∞) + 1) := lintegral_mono fun z => by
          beta_reduce
          have hsub : (Finset.range (N + 1)).filter (fun a => t < f a z) ⊆
              insert 0 (turnSteps ms z) := by
            intro a ha
            rw [Finset.mem_filter] at ha
            by_contra hn
            have : f a z = 0 := if_neg hn
            linarith [ha.2]
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      _ = (∫⁻ z, ((turnSteps ms z).card : ℝ≥0∞)) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const,
            PairsWeak.volume_univ_torus, mul_one]
      _ ≤ ENNReal.ofReal (turnCost ms) + 1 :=
          add_le_add (PairsWeak.lintegral_card_turnSteps_le hv) le_rfl
      _ = ENNReal.ofReal (1 + turnCost ms) := by
          rw [ENNReal.ofReal_add zero_le_one hρ, ENNReal.ofReal_one, add_comm]
  -- Step 3.
  have hB2 : ∀ t, 0 < t →
      ∫⁻ z, (((Finset.range (N + 1)).filter fun a => t < f a z).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + 3 * Real.log (1/ε)) * shearCost ms / t) := by
    intro t ht
    refine le_trans (lintegral_mono fun z => ?_)
      (PairsWeak.lintegral_card_omegaStar_gt_le hε hε1 hv ht)
    beta_reduce
    have hsub : (Finset.range (N + 1)).filter (fun a => t < f a z) ⊆
        (insert 0 (turnSteps ms z)).filter fun a =>
          t < omegaStar ε ms a (nextStep ms z a) (traj ms a z).1 := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      by_cases hn : a ∈ insert 0 (turnSteps ms z)
      · have : f a z = Y a z := if_pos hn
        exact ⟨hn, by rw [this] at ha; exact ha.2⟩
      · have : f a z = 0 := if_neg hn
        linarith [ha.2]
    exact_mod_cast Finset.card_le_card hsub
  have hbound : ∫⁻ z, ENNReal.ofReal (bigOmega ε ms z) ≤ ENNReal.ofReal ((1 + turnCost ms) *
      (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms)))) := by
    rw [hlint, mul_assoc 4]
    exact PairsWeak.lintegral_layer_le (by linarith) (mul_nonneg (by linarith) hσ) _ hB1 hB2
  have hint : Integrable (bigOmega ε ms) :=
    ⟨hΩm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hΩ0)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hΩm, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΩ0) hΩm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) ?_) hbound
  have : 0 ≤ 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hσ) (by linarith)
  linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + 4 * (1 + 3 * Real.log (1/ε)) *
    shearCost ms / (1 + turnCost ms))]

end Bressan.Turns
