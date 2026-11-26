import Bressan.TurnsPairs
import Bressan.TurnsGeometry
import Bressan.TurnsTheoremMeasure

/-! # Theorem 1 of the paper *Mixing by turns and shears*

Let `μ` have density `(π ε²)⁻¹` on the pairs `(z, w)` with `d(z, w) < ε`, `z ∈ E ∩ Φ(A_1)`,
`Φ⁻¹(z)` in the band of points of `A_1` at distance at least `κ/16` from its complement, and
`w ∉ E ∪ Φ(A_1)`. Its marginals are at most Lebesgue measure, its mass exceeds `κ/8` because `E` is
mixed, and `Φ⁻¹` carries almost every pair at truncated distance `ε` to a pair at distance at least
`κ/16`. Lemma 4 applied to `Φ⁻¹` and `μ` gives the first inequality, and the monotonicity of
`θ ↦ θ (1 + log (1 + θ₀/θ))` gives the second. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

open TheoremOne in
/-- Theorem 1 follows from Lemma 4. -/
theorem lower_bound_of_pairs (H : PairsBound) : LowerBound := by
  intro κ η ε hκ0 hκ hη0 hη hε0 hε ms hms E hE hmix hsymm
  have hε2 : ε ≤ 1/2 := by linarith
  have hε1 : ε < 1 := by linarith
  have hinv := valid_inverse hms
  -- `Ψ = Φ⁻¹` and `D = Φ(A_1) = Ψ⁻¹(A_1)`
  set Ψ := compose (inverse ms) with hΨdef
  have hΨ : MeasurePreserving Ψ volume volume := measurePreserving_compose hinv
  have hΨm : Measurable Ψ := hΨ.measurable
  set D := Ψ ⁻¹' stripes 1 with hDdef
  have hD : MeasurableSet D := hΨm (measurableSet_stripes 1)
  have hΦD : compose ms '' stripes 1 = D := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      show Ψ (compose ms a) ∈ stripes 1
      rw [hΨdef, compose_inverse_compose hms]
      exact ha
    · intro hz
      exact ⟨Ψ z, hz, compose_compose_inverse hms z⟩
  rw [hΦD, symmDiff_def] at hsymm
  change volume.real (D \ E ∪ E \ D) ≤ η at hsymm
  rw [measureReal_union disjoint_sdiff_sdiff (hE.diff hD)] at hsymm
  -- the set `P` of pairs and the measure `μ`
  set Bp := Ψ ⁻¹' band κ with hBp
  have hBpm : MeasurableSet Bp := hΨm (measurableSet_band κ)
  set P := near ε ∩ (E ∩ Bp) ×ˢ (Eᶜ ∩ Dᶜ) with hPdef
  have hPm : MeasurableSet P :=
    (measurableSet_near ε).inter ((hE.inter hBpm).prod (hE.compl.inter hD.compl))
  have hPnear : P ⊆ near ε := inter_subset_left
  have hmarg : MarginalsLe (pairMeasure ε P) := marginalsLe_pairMeasure hε0 hε2 hPnear
  haveI : IsFiniteMeasure (pairMeasure ε P) := isFiniteMeasure_pairMeasure hε0 hε2 hPnear
  -- the mass of `μ`
  have hmass : κ/8 < (pairMeasure ε P).real univ := by
    rw [measureReal_pairMeasure_univ]
    have hQ := measureReal_near_mixed hε0.le hε2 hE hmix
    have hcover : near ε ∩ E ×ˢ Eᶜ ⊆ ((P ∪ near ε ∩ (E \ D) ×ˢ univ) ∪
        near ε ∩ univ ×ˢ (D \ E)) ∪ near ε ∩ (D \ Bp) ×ˢ univ := by
      rintro ⟨z, w⟩ ⟨hn, hz, hw⟩
      by_cases hwD : w ∈ D
      · exact Or.inl (Or.inr ⟨hn, trivial, hwD, hw⟩)
      · by_cases hzB : z ∈ Bp
        · exact Or.inl (Or.inl (Or.inl ⟨hn, ⟨hz, hzB⟩, hw, hwD⟩))
        · by_cases hzD : z ∈ D
          · exact Or.inr ⟨hn, ⟨hzD, hzB⟩, trivial⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hn, ⟨hz, hzD⟩, trivial⟩))
    have hm := measureReal_mono (μ := volume) hcover
    have u1 := measureReal_union_le (μ := volume)
      (P ∪ near ε ∩ (E \ D) ×ˢ univ ∪ near ε ∩ univ ×ˢ (D \ E)) (near ε ∩ (D \ Bp) ×ˢ univ)
    have u2 := measureReal_union_le (μ := volume)
      (P ∪ near ε ∩ (E \ D) ×ˢ univ) (near ε ∩ univ ×ˢ (D \ E))
    have u3 := measureReal_union_le (μ := volume) P (near ε ∩ (E \ D) ×ˢ univ)
    rw [measureReal_near_inter_prod_univ hε0.le hε2 (hE.diff hD)] at u3
    rw [measureReal_near_inter_univ_prod hε0.le hε2 (hD.diff hE)] at u2
    rw [measureReal_near_inter_prod_univ hε0.le hε2 (hD.diff hBpm)] at u1
    have hDvol : volume.real D = 1/2 := by
      rw [measureReal_def, hΨ.measure_preimage (measurableSet_stripes 1).nullMeasurableSet,
        volume_stripes_one]
      norm_num
    have hEvol : volume.real D ≤ volume.real (D \ E) + volume.real E := by
      refine le_trans (measureReal_mono (μ := volume) (s₂ := (D \ E) ∪ E) ?_)
        (measureReal_union_le _ _)
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hband : volume.real (D \ Bp) = κ/8 := by
      rw [← preimage_sdiff, measureReal_def,
        hΨ.measure_preimage ((measurableSet_stripes 1).diff (measurableSet_band κ)).nullMeasurableSet,
        ← measureReal_def, measureReal_stripes_one_diff_band hκ0 hκ]
    have hpi : 0 < Real.pi * ε ^ 2 := by positivity
    have hED := measureReal_nonneg (μ := volume) (s := E \ D)
    have hvE : 1/2 - η ≤ volume.real E := by linarith
    have hX : κ/8 < κ * volume.real E - (volume.real (E \ D) + volume.real (D \ E)) - κ/8 := by
      have := mul_le_mul_of_nonneg_left hvE hκ0.le
      nlinarith
    have hP : Real.pi * ε ^ 2 * (κ/8) < volume.real P := by
      have := mul_lt_mul_of_pos_left hX hpi
      nlinarith
    calc κ/8 = (Real.pi * ε ^ 2)⁻¹ * (Real.pi * ε ^ 2 * (κ/8)) := by field_simp
      _ < (Real.pi * ε ^ 2)⁻¹ * volume.real P := mul_lt_mul_of_pos_left hP (inv_pos.2 hpi)
  -- the integrand is at least `log (κ/(16ε))` on `P`
  have hpt : ∀ p ∈ P, Real.log (κ/(16*ε)) ≤
      Real.log (truncDist ε (Ψ p.1) (Ψ p.2) / truncDist ε p.1 p.2) := by
    rintro ⟨z, w⟩ ⟨hn, ⟨-, hzB⟩, -, hwD⟩
    have h1 : truncDist ε z w = ε := max_eq_right (le_of_lt hn)
    have h2 : κ/16 ≤ truncDist ε (Ψ z) (Ψ w) := (le_tdist_of_band hzB hwD).trans (le_max_left _ _)
    show Real.log (κ/(16*ε)) ≤ Real.log (truncDist ε (Ψ z) (Ψ w) / truncDist ε z w)
    rw [h1, ← div_div]
    apply Real.log_le_log (by positivity)
    gcongr
  have hint : Integrable (fun p : TwoTorus × TwoTorus =>
      Real.log (truncDist ε (Ψ p.1) (Ψ p.2) / truncDist ε p.1 p.2)) (pairMeasure ε P) := by
    refine Integrable.of_bound ?_ (Real.log (1/ε)) (ae_of_all _ fun p => ?_)
    · exact ((measurable_truncDist_comp ε hΨm).div
        (measurable_truncDist_comp ε measurable_id)).log.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_log_div_truncDist_le hε0 hε1.le _ _ _ _
  have hae : ∀ᵐ p ∂(pairMeasure ε P), Real.log (κ/(16*ε)) ≤
      Real.log (truncDist ε (Ψ p.1) (Ψ p.2) / truncDist ε p.1 p.2) :=
    Measure.ae_smul_measure ((ae_restrict_mem hPm).mono hpt) _
  have hlow := mass_mul_le_integral hint hae
  have hH := H ε hε0 hε1 (inverse ms) hinv (pairMeasure ε P) hmarg
  rw [turnCost_inverse, shearCost_inverse] at hH
  have hlogpos : 0 < Real.log (κ/(16*ε)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have first : κ/8 * Real.log (κ/(16*ε)) ≤ 10 * turnCost ms + 2 * (1 + turnCost ms) *
      (1 + Real.log (1 + 4 * (1 + 3 * Real.log (1/ε)) * shearCost ms / (1 + turnCost ms))) :=
    calc κ/8 * Real.log (κ/(16*ε)) ≤ (pairMeasure ε P).real univ * Real.log (κ/(16*ε)) :=
          mul_le_mul_of_nonneg_right hmass.le hlogpos.le
      _ ≤ _ := hlow
      _ ≤ _ := hH
  exact ⟨first, fun hsq =>
    second_of_first hκ0 hκ hε0 hsq (turnCost_nonneg ms) (shearCost_nonneg ms) first⟩

/-- Theorem 1 of the paper *Mixing by turns and shears*. -/
theorem lower_bound : LowerBound := lower_bound_of_pairs pairs_bound

end Bressan.Turns
