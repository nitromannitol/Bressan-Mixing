import Superexponential.Chord

/-!
# The chord estimate for a flow whose time-one map is close in measure to the moves

The paper's last step: if the time-one map `Φ` of the flow is close in measure to a
measure-preserving injective map `Ψ` that carries `A = A_1` to `A_h` (`h = 1/N`) up to a null
set, then `Φ(A)` differs from `A_h` by a small area, because the boundary of `A_h` has area zero:
the points that `Φ` and `Ψ` put on different sides of it are either points where `Φ` and `Ψ` are
far apart, or points that `Ψ` carries near the `2N` horizontal circles bounding `A_h`. Then the
chord estimate of General B (`Superexponential.chordEstimate`, whose proof we follow) bounds the
deviation in every disk.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff ENNReal NNReal

namespace Superexponential.Ambrosio

open Smoothing.Chord Smoothing.Repair

/-- The preimage of any set under a measure-preserving map has at most its outer measure. -/
theorem measure_preimage_le_of_measurePreserving {f : TwoTorus → TwoTorus}
    (hf : MeasurePreserving f volume volume) (S : Set TwoTorus) :
    volume (f ⁻¹' S) ≤ volume S := by
  calc volume (f ⁻¹' S) ≤ volume (f ⁻¹' toMeasurable volume S) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = volume (toMeasurable volume S) :=
        hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = volume S := measure_toMeasurable S

/-- Two heights of the torus on different sides of the boundary of `A_{1/N}` and at distance
less than `ρ` are within `ρ` of one of the `2N` boundary heights `k/(2N)`. -/
theorem near_boundary_of_mem_ne {N : ℕ} (hN : 0 < N) {ρ : ℝ} {w w' : TwoTorus}
    (hd : dist w w' < ρ)
    (hne : ¬ (w ∈ quotientStripes (1 / (N : ℝ)) ↔ w' ∈ quotientStripes (1 / (N : ℝ)))) :
    ∃ k ∈ Finset.range (2 * N), dist w.2 (((k : ℝ) / (2 * N) : ℝ) : UnitAddCircle) < ρ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set y : ℝ := (AddCircle.measurableEquivIco 1 0 w.2 : ℝ) with hy
  set y' : ℝ := (AddCircle.measurableEquivIco 1 0 w'.2 : ℝ) with hy'
  have hwy : ((y : ℝ) : UnitAddCircle) = w.2 := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  have hwy' : ((y' : ℝ) : UnitAddCircle) = w'.2 := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  -- the circle distance
  have hd2 : dist w.2 w'.2 < ρ := lt_of_le_of_lt (le_max_right _ _) hd
  set j : ℤ := round (y - y') with hj
  have hjd : |y - (y' + j)| < ρ := by
    rw [← hwy, ← hwy', dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hd2
    rwa [show y - (y' + j) = y - y' - round (y - y') by rw [hj]; ring]
  -- membership is the parity of `⌊2N y⌋`
  have hmem : ∀ (z : TwoTorus), z ∈ quotientStripes (1 / (N : ℝ)) ↔
      Even ⌊(2 * N) * (AddCircle.measurableEquivIco 1 0 z.2 : ℝ)⌋ := by
    intro z
    change Even ⌊(AddCircle.measurableEquivIco 1 0 z.2 : ℝ) / (1 / (N : ℝ) / 2)⌋ ↔ _
    rw [show (AddCircle.measurableEquivIco 1 0 z.2 : ℝ) / (1 / (N : ℝ) / 2) =
      (2 * N) * (AddCircle.measurableEquivIco 1 0 z.2 : ℝ) by field_simp]
  rw [hmem, hmem] at hne
  set a : ℝ := (2 * N) * y
  set b : ℝ := (2 * N) * (y' + j)
  have hb : ⌊b⌋ = ⌊(2 * N) * y'⌋ + 2 * N * j := by
    rw [show b = (2 * N) * y' + ((2 * N * j : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  have hfl : ⌊a⌋ ≠ ⌊b⌋ := by
    intro h
    apply hne
    change Even ⌊a⌋ ↔ Even ⌊(2 * N) * y'⌋
    rw [h, hb, Int.even_add]
    simp
  have hab : |a - b| < 2 * N * ρ := by
    rw [show a - b = (2 * N) * (y - (y' + j)) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    exact mul_lt_mul_of_pos_left hjd (by positivity)
  -- an integer between `a` and `b`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |a - k| < 2 * N * ρ := by
    rcases lt_or_gt_of_ne hfl with h | h
    · refine ⟨⌊b⌋, ?_⟩
      have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
      have h2 : a < ⌊b⌋ := by
        have := Int.lt_floor_add_one a
        have h3 : ⌊a⌋ + 1 ≤ ⌊b⌋ := h
        have h4 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ ⌊b⌋ := by exact_mod_cast h3
        push_cast at h4
        linarith
      rw [abs_lt] at hab ⊢
      constructor <;> linarith
    · refine ⟨⌊a⌋, ?_⟩
      have h1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
      have h2 : b < ⌊a⌋ := by
        have := Int.lt_floor_add_one b
        have h3 : ⌊b⌋ + 1 ≤ ⌊a⌋ := h
        have h4 : ((⌊b⌋ + 1 : ℤ) : ℝ) ≤ ⌊a⌋ := by exact_mod_cast h3
        push_cast at h4
        linarith
      rw [abs_lt] at hab ⊢
      constructor <;> linarith
  -- reduce `k` modulo `2N`
  have h2N : (0 : ℤ) < 2 * N := by positivity
  refine ⟨(k % (2 * N)).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]
    have h1 := Int.emod_lt_of_pos k h2N
    have h0 := Int.emod_nonneg k h2N.ne'
    omega
  · have hcast : (((k % (2 * N)).toNat : ℕ) : ℝ) = ((k % (2 * N) : ℤ) : ℝ) := by
      have h0 := Int.emod_nonneg k h2N.ne'
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [hcast]
    have hk' : (k : ℝ) = ((k % (2 * N) : ℤ) : ℝ) + ((k / (2 * N) : ℤ) : ℝ) * (2 * N) := by
      have := Int.emod_add_mul_ediv k (2 * N)
      have : (k : ℝ) = ((k % (2 * N) + 2 * N * (k / (2 * N)) : ℤ) : ℝ) := by rw [this]
      rw [this]; push_cast; ring
    have hcoe : ((((k % (2 * N) : ℤ) : ℝ) / (2 * N) : ℝ) : UnitAddCircle) =
        (((k : ℝ) / (2 * N) : ℝ) : UnitAddCircle) := by
      rw [hk', add_div, mul_div_assoc, div_self (by positivity), mul_one, AddCircle.coe_add,
        show ((((k / (2 * N) : ℤ) : ℝ)) : UnitAddCircle) = 0 from
          (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k / (2 * N), by simp⟩, add_zero]
    rw [hcoe, ← hwy, dist_eq_norm, ← AddCircle.coe_sub]
    rw [UnitAddCircle.norm_eq]
    refine lt_of_le_of_lt ((round_le _ 0).trans
      (le_of_eq (show |y - k / (2 * N) - ((0 : ℤ) : ℝ)| = |y - k / (2 * N)| by simp))) ?_
    rw [show y - k / (2 * N) = (a - k) / (2 * N) by
      simp only [a]; field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N),
      div_lt_iff₀ (by positivity)]
    linarith

/-- The points of the torus within `ρ` of a point on the other side of the boundary of `A_{1/N}`
have area at most `4 N ρ`. -/
theorem volume_near_boundary_le {N : ℕ} (hN : 0 < N) (ρ : ℝ) :
    volume {w : TwoTorus | ∃ w', dist w w' < ρ ∧
      ¬ (w ∈ quotientStripes (1 / (N : ℝ)) ↔ w' ∈ quotientStripes (1 / (N : ℝ)))} ≤
      ENNReal.ofReal (4 * N * ρ) := by
  have hsub : {w : TwoTorus | ∃ w', dist w w' < ρ ∧
      ¬ (w ∈ quotientStripes (1 / (N : ℝ)) ↔ w' ∈ quotientStripes (1 / (N : ℝ)))} ⊆
      ⋃ k ∈ Finset.range (2 * N),
        (univ ×ˢ Metric.ball ((((k : ℝ) / (2 * N) : ℝ) : UnitAddCircle)) ρ) := by
    rintro w ⟨w', hd, hne⟩
    obtain ⟨k, hk, hdk⟩ := near_boundary_of_mem_ne hN hd hne
    exact mem_iUnion₂.2 ⟨k, hk, mem_univ _, hdk⟩
  have hball : ∀ c : UnitAddCircle,
      volume (univ ×ˢ Metric.ball c ρ : Set TwoTorus) ≤ ENNReal.ofReal (2 * ρ) := by
    intro c
    rw [Measure.volume_eq_prod, Measure.prod_prod, AddCircle.measure_univ, ENNReal.ofReal_one,
      one_mul]
    refine (measure_mono Metric.ball_subset_closedBall).trans ?_
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc volume _ ≤ volume (⋃ k ∈ Finset.range (2 * N),
        (univ ×ˢ Metric.ball ((((k : ℝ) / (2 * N) : ℝ) : UnitAddCircle)) ρ : Set TwoTorus)) :=
        measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (2 * N),
        volume (univ ×ˢ Metric.ball ((((k : ℝ) / (2 * N) : ℝ) : UnitAddCircle)) ρ :
          Set TwoTorus) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (2 * N), ENNReal.ofReal (2 * ρ) :=
        Finset.sum_le_sum fun k _ => hball _
    _ = ENNReal.ofReal (4 * N * ρ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show ((2 * N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * N : ℕ) : ℝ) by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

/-- **Closeness in measure gives a small symmetric difference.** If the measure-preserving
bijection `Φ` of the torus is within `ρ` of the measure-preserving injective map `Ψ` outside a set
of area at most `ρ`, and `Ψ` carries `A = A_1` to `A_{1/N}` up to a null set, then `Φ(A)` differs
from `A_{1/N}` by an area at most `ρ + 4 N ρ`. -/
theorem volume_real_image_symmDiff_le_of_close (Φ : TwoTorus ≃ᵐ TwoTorus)
    (Ψ : TwoTorus → TwoTorus) {N : ℕ} {ρ : ℝ} (hΦ : MeasurePreserving Φ volume volume)
    (hΨ : MeasurePreserving Ψ volume volume) (hinj : Function.Injective Ψ)
    (hnull : volume ((Ψ '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0) (hN : 0 < N) (hρ : 0 ≤ ρ)
    (hclose : volume {z | ρ ≤ dist (Φ z) (Ψ z)} ≤ ENNReal.ofReal ρ) :
    volume.real ((Φ '' quotientHalfBand) ∆ quotientStripes (1 / (N : ℝ))) ≤ ρ + 4 * N * ρ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [stripes_eq_quotientStripes one_pos, stripes_eq_quotientStripes (by positivity)] at hnull
  have hnull' : volume (quotientHalfBand ∆ quotientStripes 1) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp Smoothing.TorusArea.halfBand_stripes_null
  set S' := quotientHalfBand
  set A := quotientStripes 1
  set T := quotientStripes (1 / (N : ℝ))
  set Bad := {z | ρ ≤ dist (Φ z) (Ψ z)}
  set Bd := {w : TwoTorus | ∃ w', dist w w' < ρ ∧ ¬ (w ∈ T ↔ w' ∈ T)}
  set Nul := (Ψ '' A) ∆ T
  have step1 : (Φ '' A) ∆ T ⊆ Φ '' (Bad ∪ Ψ ⁻¹' Bd ∪ Ψ ⁻¹' Nul) := by
    rintro y (⟨⟨z, hzA, rfl⟩, hyT⟩ | ⟨hyT, hyA⟩)
    · refine ⟨z, ?_, rfl⟩
      by_cases hb : z ∈ Bad
      · exact Or.inl (Or.inl hb)
      by_cases hbd : Ψ z ∈ Bd
      · exact Or.inl (Or.inr hbd)
      have hd : dist (Ψ z) (Φ z) < ρ := by
        rw [dist_comm]; exact not_le.mp hb
      have hiff : Ψ z ∈ T ↔ Φ z ∈ T := by
        by_contra h; exact hbd ⟨Φ z, hd, h⟩
      exact Or.inr (Or.inl ⟨⟨z, hzA, rfl⟩, fun h => hyT (hiff.mp h)⟩)
    · refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      set z := Φ.symm y
      have hzy : Φ z = y := Φ.apply_symm_apply y
      have hzA : z ∉ A := fun h => hyA ⟨z, h, hzy⟩
      by_cases hb : z ∈ Bad
      · exact Or.inl (Or.inl hb)
      by_cases hbd : Ψ z ∈ Bd
      · exact Or.inl (Or.inr hbd)
      have hd : dist (Ψ z) (Φ z) < ρ := by
        rw [dist_comm]; exact not_le.mp hb
      have hiff : Ψ z ∈ T ↔ Φ z ∈ T := by
        by_contra h; exact hbd ⟨Φ z, hd, h⟩
      refine Or.inr (Or.inr ⟨hiff.mpr (hzy ▸ hyT), ?_⟩)
      rintro ⟨a, haA, ha⟩
      exact hzA (hinj ha ▸ haA)
  have step2 : (Φ '' S') ∆ T ⊆ Φ '' (S' ∆ A) ∪ Φ '' (Bad ∪ Ψ ⁻¹' Bd ∪ Ψ ⁻¹' Nul) := by
    refine (symmDiff_triangle (Φ '' S') (Φ '' A) T).trans (union_subset_union ?_ step1)
    rw [image_symmDiff Φ.injective]
  have step3 : volume ((Φ '' S') ∆ T) ≤ ENNReal.ofReal (ρ + 4 * N * ρ) := by
    refine (measure_mono step2).trans ((measure_union_le _ _).trans ?_)
    rw [volume_image_of_measurePreserving Φ hΦ, volume_image_of_measurePreserving Φ hΦ, hnull',
      zero_add, ENNReal.ofReal_add hρ (by positivity), ← add_zero (ENNReal.ofReal _ + _)]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hclose ?_)) ?_)
    · exact (measure_preimage_le_of_measurePreserving hΨ _).trans (volume_near_boundary_le hN ρ)
    · exact (measure_preimage_le_of_measurePreserving hΨ _).trans hnull.le
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) step3

/-- **The chord estimate, with the error measured by the symmetric difference** (the proof of
General B's `chordEstimate`, from its middle step on). -/
theorem deviation_le_of_symmDiff (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) {N : ℕ}
    {r η : ℝ} (hcomm : ∀ p, project (X.trajectory 1 p) = Φ (project p))
    (herr : volume.real ((Φ '' quotientHalfBand) ∆ quotientStripes (1 / (N : ℝ))) ≤ η)
    (hN : 0 < N) (hr : 0 < r) (hr1 : r ≤ 1) (p : Plane) :
    deviation X r p ≤ 1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hpos : 0 < Real.pi * r ^ 2 := by positivity
  set E := Φ '' quotientHalfBand with hEdef
  set T := quotientStripes (1 / (N : ℝ)) with hTdef
  have hEm : MeasurableSet E := Φ.measurableSet_image.mpr quotientHalfBand_measurable
  have hTm : MeasurableSet T := measurable_quotientStripes _
  have hη : 0 ≤ η := le_trans measureReal_nonneg herr
  have hcolor : finalColor X =ᵐ[volume] project ⁻¹' E := finalColor_eq_project_ae X Φ hcomm
  have hball : volume.real (Metric.ball p r ∩ finalColor X) =
      volume.real (Metric.ball p r ∩ project ⁻¹' E) :=
    measureReal_congr ((ae_eq_refl _).inter hcolor)
  have hdiff := abs_volume_real_ball_lift_sub_le hEm hTm p hr1
  have hstripe : project ⁻¹' T = Smoothing.stripeSet (1 / (N : ℝ)) := project_quotientStripes hN
  have hideal := ideal_disk_discrepancy hh hr p
  rw [plane_ball_area p hr.le, ← hstripe] at hideal
  have hmain : |volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2| ≤
      1 / (N : ℝ) * r / 2 + 4 * η := by
    have : |volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2| ≤
        |volume.real (Metric.ball p r ∩ project ⁻¹' E) -
          volume.real (Metric.ball p r ∩ project ⁻¹' T)| +
        |volume.real (Metric.ball p r ∩ project ⁻¹' T) - Real.pi * r ^ 2 / 2| :=
      abs_sub_le _ _ _
    linarith
  unfold deviation
  rw [hball]
  have e1 : volume.real (Metric.ball p r ∩ project ⁻¹' E) / (Real.pi * r ^ 2) - 1 / 2 =
      (volume.real (Metric.ball p r ∩ project ⁻¹' E) - Real.pi * r ^ 2 / 2) /
        (Real.pi * r ^ 2) := by
    field_simp
  rw [e1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e2 : (1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) =
      1 / (N : ℝ) * r / 2 + 8 * η := by
    field_simp
  rw [e2]
  linarith

end Superexponential.Ambrosio
