import Bressan.TwoDirectionsBasic
import Bressan.TurnsTheoremMeasure

/-! # Mixing forces stretch under the inverse

The first endpoint has inverse image in the band of heights $[1/8,3/8]$. The
second endpoint lies outside the image of the lower half. Mixing and the bound
on the symmetric difference give these pairs mass at least $κ/8$. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.TwoDirections

open Turns.TheoremOne

private theorem mixed_pair_area {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hr : ε ≤ 1/2)
    {B E : Set Turns.TwoTorus} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hmix : Turns.Mixed E κ ε) :
    κ * (Real.pi * ε ^ 2) * volume.real B ≤ volume.real (near ε ∩ B ×ˢ Eᶜ) := by
  have pt (z : Turns.TwoTorus) :
      ENNReal.ofReal (κ * (Real.pi * ε ^ 2)) ≤ volume (Turns.disk z ε ∩ Eᶜ) := by
    have hd : volume.real (Turns.disk z ε) = Real.pi * ε ^ 2 := by
      rw [measureReal_def, Turns.volume_disk _ hε.le hr, ENNReal.toReal_ofReal (by positivity)]
    have hsplit := measureReal_sdiff_add_inter (μ := volume) (s := Turns.disk z ε) hE
    have hup := (hmix z).2
    rw [← sdiff_eq, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [hd] at hsplit hup
    linarith
  have key : ENNReal.ofReal (κ * (Real.pi * ε ^ 2)) * volume B ≤ volume (near ε ∩ B ×ˢ Eᶜ) := by
    rw [volume_near_inter_prod ε hB hE.compl, ← setLIntegral_const]
    exact lintegral_mono pt
  have h := ENNReal.toReal_mono (measure_ne_top _ _) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- The disk coupling in the proof of Theorem 1 in Section 2, stated for the inverse map $Ψ$. -/
theorem exists_separated_pairs {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε < 1/8)
    {Ψ : Turns.TwoTorus → Turns.TwoTorus} (hΨ : MeasurePreserving Ψ volume volume)
    {E : Set Turns.TwoTorus} (hE : MeasurableSet E) (hmix : Turns.Mixed E κ ε)
    (hδ : volume.real ((Ψ ⁻¹' Turns.stripes 1) ∆ E) ≤ κ / 8) :
    ∃ μ : Measure (Turns.TwoTorus × Turns.TwoTorus), Turns.MarginalsLe μ ∧ κ / 8 ≤ μ.real univ ∧
      ∀ᵐ p ∂μ, Turns.truncDist ε p.1 p.2 = ε ∧ 1 / 8 ≤ Turns.tdist (Ψ p.1) (Ψ p.2) := by
  let F := Ψ ⁻¹' Turns.stripes 1
  let B := Ψ ⁻¹' band 2
  let P := near ε ∩ B ×ˢ Fᶜ
  have hr : ε ≤ 1/2 := by linarith
  have hF : MeasurableSet F := hΨ.measurable (Turns.measurableSet_stripes 1)
  have hB : MeasurableSet B := hΨ.measurable (measurableSet_band 2)
  have hP : MeasurableSet P := (measurableSet_near ε).inter (hB.prod hF.compl)
  have hsub : P ⊆ near ε := inter_subset_left
  refine ⟨pairMeasure ε P, marginalsLe_pairMeasure hε hr hsub, ?_, ?_⟩
  · have harea : volume.real B = 1/4 := by
      rw [measureReal_def, hΨ.measure_preimage (measurableSet_band 2).nullMeasurableSet,
        band, volume_height_mem measurableSet_Icc, Real.volume_Icc]
      · norm_num
      · intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hmixArea := mixed_pair_area hκ hε hr hB hE hmix
    rw [harea] at hmixArea
    have hdiff : volume.real (F \ E) ≤ κ/8 :=
      (measureReal_mono (s₂ := F ∆ E) (fun _ hx => Or.inl hx)).trans hδ
    have cover : near ε ∩ B ×ˢ Eᶜ ⊆ P ∪ near ε ∩ univ ×ˢ (F \ E) := by
      rintro ⟨z,w⟩ ⟨hn,hz,hw⟩
      by_cases h : w ∈ F
      · exact Or.inr ⟨hn, trivial, h, hw⟩
      · exact Or.inl ⟨hn, hz, h⟩
    have hu := (measureReal_mono (μ := volume) cover).trans (measureReal_union_le _ _)
    rw [measureReal_near_inter_univ_prod hε.le hr (hF.diff hE)] at hu
    rw [measureReal_pairMeasure_univ, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ Real.pi * ε^2 by positivity)]
  · apply Measure.ae_smul_measure _ _
    filter_upwards [ae_restrict_mem hP] with p hp
    have hs := le_tdist_of_band (κ := 2) hp.2.1 hp.2.2
    exact ⟨max_eq_right (le_of_lt hp.1), by linarith⟩

/-- The numerical estimate for $L≥16$ at the end of the proof of Theorem 1 in Section 2. -/
theorem lower_bound_of_mass {κ L m A : ℝ} (hκ : 0 < κ) (hL : 16 ≤ L) (hA : 0 ≤ A)
    (hm : κ / 8 ≤ m)
    (h : m * (L - Real.log 8 - Real.log (5 + 2 * L)) ≤ (10 + 220 * Real.log (5 + 2 * L)) * A) :
    κ / 6400 * L / Real.log L ≤ A := by
  have hL0 : 0 < L := by linarith
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 (by linarith [Real.exp_one_lt_three])
  have hlog3 : 2 * Real.log 3 ≤ Real.log L := by
    have h9 := Real.log_le_log (by norm_num : 0 < (3:ℝ)^2) (by linarith : (3:ℝ)^2 ≤ L)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h9
  have hb : Real.log (5 + 2 * L) ≤ 3/2 * Real.log L := by
    have ht := Real.log_le_log (by linarith : 0 < 5 + 2*L) (by linarith : 5 + 2*L ≤ 3*L)
    rw [Real.log_mul (by norm_num) hL0.ne'] at ht
    linarith
  have hratio := Real.log_le_sub_one_of_pos (by positivity : 0 < L/16)
  rw [Real.log_div hL0.ne' (by norm_num),
    show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at hratio
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have head : L/2 ≤ L - Real.log 8 - Real.log (5 + 2 * L) := by
    rw [hl8]
    norm_num at hratio
    linarith [Real.log_two_lt_d9]
  have coeff : 10 + 220 * Real.log (5 + 2*L) ≤ 400 * Real.log L := by linarith
  have main := (mul_le_mul_of_nonneg_left head (show 0 ≤ m by linarith)).trans
    (h.trans (mul_le_mul_of_nonneg_right coeff hA))
  apply (div_le_iff₀ (by linarith : 0 < Real.log L)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hm hL0.le]

/-- The positive-logarithm form of Proposition 2 applied to the inverse word gives Theorem 1. -/
theorem lower_bound_of_pairs (hpairs : PairsBound) : LowerBound := by
  intro κ ε hκ _ hε hε' ms hms E hE hmix hδ
  have ht : Real.exp (-(16:ℝ)) < 1/8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp 16])
  have hr := lt_of_le_of_lt hε' ht
  have hr1 : ε < 1 := by linarith
  have hL : 16 ≤ Real.log (1/ε) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε hε'
    rw [Real.log_exp] at this
    linarith
  let Ψ := compose (inverse ms)
  have hinv := valid_inverse hms
  have hΨ := measurePreserving_compose hinv
  have img : compose ms '' Turns.stripes 1 = Ψ ⁻¹' Turns.stripes 1 := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      change compose (inverse ms) (compose ms a) ∈ Turns.stripes 1
      rwa [compose_inverse_compose hms]
    · intro hz
      exact ⟨Ψ z, hz, compose_compose_inverse hms z⟩
  rw [img] at hδ
  obtain ⟨μ,hμ,hm,hsep⟩ := exists_separated_pairs hκ hε hr hΨ hE hmix hδ
  haveI : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (volume : Measure Turns.TwoTorus) univ)⟩
    simpa only [univ_prod_univ] using (hμ univ MeasurableSet.univ).1
  let f (p : Turns.TwoTorus × Turns.TwoTorus) :=
    max 0 (Real.log (Turns.truncDist ε (Ψ p.1) (Ψ p.2) / Turns.truncDist ε p.1 p.2))
  have hint : Integrable f μ := by
    refine Integrable.of_bound ?_ (Real.log (1/ε)) ?_
    · exact (measurable_const.max (((measurable_truncDist_comp ε hΨ.measurable).div
        (measurable_truncDist_comp ε measurable_id)).log)).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      have hlog := abs_log_div_truncDist_le hε hr1.le (Ψ p.1) (Ψ p.2) p.1 p.2
      dsimp [f]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le ((abs_nonneg _).trans hlog) ((le_abs_self _).trans hlog)
  have hlow : μ.real univ * (Real.log (1/ε) - Real.log 8) ≤ ∫ p, f p ∂μ := by
    apply mass_mul_le_integral hint
    filter_upwards [hsep] with p hp
    apply le_trans _ (le_max_right _ _)
    rw [hp.1]
    have hd : 1/8 ≤ Turns.truncDist ε (Ψ p.1) (Ψ p.2) := hp.2.trans (le_max_left _ _)
    have hq : (1/8) / ε ≤ Turns.truncDist ε (Ψ p.1) (Ψ p.2) / ε :=
      div_le_div_of_nonneg_right hd hε.le
    have heq : Real.log (1/ε) - Real.log 8 = Real.log ((1/8) / ε) := by
      rw [Real.log_div (show (1/8 : ℝ) ≠ 0 by norm_num) hε.ne']
      simp only [one_div, Real.log_inv]
      ring
    rw [heq]
    exact Real.log_le_log (by positivity) hq
  have hu := hpairs ε hε hr1 (inverse ms) hinv μ hμ
  rw [turnCost_inverse, cost_inverse] at hu
  have hc : turnCost ms ≤ cost ms := le_add_of_nonneg_right (shearCost_nonneg ms)
  have hA : 0 ≤ cost ms := (turnCost_nonneg ms).trans hc
  apply lower_bound_of_mass hκ hL hA hm
  linarith [hlow.trans hu]

end Bressan.TwoDirections
