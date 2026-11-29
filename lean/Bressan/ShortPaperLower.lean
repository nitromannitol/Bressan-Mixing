import Bressan.Statement
import Bressan.TurnsPairsBlocks
import Bressan.TurnsStep1
import Bressan.TurnsPairsWeakCount
import Bressan.TwoDirectionsMixing

/-! The weighted distance makes a vertical shear's contribution proportional to its variation. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace Bressan.ShortPaper

open Bressan.Turns Bressan.Turns.Step1 Bressan.Turns.TheoremOne Bressan.Turns.PairsWeak

private abbrev Pair := Turns.TwoTorus × Turns.TwoTorus

private def weighted (ε weight : ℝ) (z w : Turns.TwoTorus) : ℝ :=
  max ε (max (dist z.1 w.1) (dist z.2 w.2 / weight))

private theorem weighted_pos {ε weight : ℝ} (hε : 0 < ε) (z w : Turns.TwoTorus) :
    0 < weighted ε weight z w := hε.trans_le (le_max_left _ _)

private theorem weighted_le_trunc {ε weight : ℝ} (hweight : 1 ≤ weight) (z w : Turns.TwoTorus) :
    weighted ε weight z w ≤ truncDist ε z w := by
  unfold weighted truncDist
  refine max_le (le_max_right _ _) ((max_le (dist_fst_le_tdist z w) ?_).trans (le_max_left _ _))
  exact (div_le_self dist_nonneg hweight).trans (Turns.Step1.dist_snd_le_tdist z w)

private theorem trunc_le_weighted_mul {ε weight : ℝ} (hε : 0 < ε) (hweight : 1 ≤ weight)
    (z w : Turns.TwoTorus) : truncDist ε z w ≤ (2 * weight) * weighted ε weight z w := by
  let d := weighted ε weight z w
  have hx : dist z.1 w.1 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hy : dist z.2 w.2 ≤ d * weight :=
    (div_le_iff₀ (by linarith)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hd : 0 ≤ d := (weighted_pos hε z w).le
  have ht : tdist z w ≤ dist z.1 w.1 + dist z.2 w.2 := by
    unfold tdist
    apply (Real.sqrt_le_iff).2
    have hxy := mul_nonneg (show 0 ≤ dist z.1 w.1 from dist_nonneg)
      (show 0 ≤ dist z.2 w.2 from dist_nonneg)
    exact ⟨by positivity, by nlinarith⟩
  have he : ε ≤ d := le_max_left _ _
  exact max_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hweight) hd])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hweight) hd])

private def potential (ε weight : ℝ) (p : Pair) : ℝ := Real.log (weighted ε weight p.1 p.2)

private def onPairs (f : Turns.TwoTorus → Turns.TwoTorus) (p : Pair) : Pair := (f p.1, f p.2)

private theorem measurable_onPairs {f : Turns.TwoTorus → Turns.TwoTorus} (hf : Measurable f) :
    Measurable (onPairs f) := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)

private theorem potential_measurable (ε weight : ℝ) : Measurable (potential ε weight) :=
  (measurable_const.max ((measurable_fst.fst.dist measurable_snd.fst).max
    ((measurable_fst.snd.dist measurable_snd.snd).div_const weight))).log

private theorem finite_of_marginals {μ : Measure Pair} (hμ : MarginalsLe μ) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt (by simpa only [univ_prod_univ] using (hμ univ MeasurableSet.univ).1)
    (measure_lt_top (volume : Measure Turns.TwoTorus) univ)⟩

private theorem potential_integrable {ε weight : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hweight : 1 ≤ weight)
    {μ : Measure Pair} (hμ : MarginalsLe μ) {f : Turns.TwoTorus → Turns.TwoTorus} (hf : Measurable f) :
    Integrable (fun p => potential ε weight (onPairs f p)) μ := by
  letI := finite_of_marginals hμ
  apply Integrable.of_bound ((potential_measurable ε weight).comp
    (measurable_onPairs hf)).aestronglyMeasurable (- Real.log ε)
  refine ae_of_all _ fun p => ?_
  have h₀ := Real.log_le_log hε (show ε ≤ weighted ε weight (f p.1) (f p.2) from le_max_left _ _)
  have h₁ := Real.log_nonpos (weighted_pos hε (weight := weight) (f p.1) (f p.2)).le
    ((weighted_le_trunc hweight _ _).trans (truncDist_mem ε hε₁ _ _).2)
  change |Real.log (weighted ε weight (f p.1) (f p.2))| ≤ -Real.log ε
  rwa [abs_of_nonpos h₁, neg_le_neg_iff]

private theorem potential_self_integrable {ε weight : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (hw : 1 ≤ weight) {μ : Measure Pair} (hm : MarginalsLe μ) :
    Integrable (potential ε weight) μ := by
  simpa only [onPairs, id_eq, Prod.mk.eta] using potential_integrable hε he hw hm measurable_id

private theorem map_marginals {μ : Measure Pair} (hμ : MarginalsLe μ)
    {f : Turns.TwoTorus → Turns.TwoTorus} (hf : MeasurePreserving f volume volume) :
    MarginalsLe (μ.map (onPairs f)) := by
  intro F hF
  rw [Measure.map_apply (measurable_onPairs hf.measurable) (hF.prod MeasurableSet.univ),
    Measure.map_apply (measurable_onPairs hf.measurable) (MeasurableSet.univ.prod hF)]
  change μ ((f ⁻¹' F) ×ˢ univ) ≤ volume F ∧ μ (univ ×ˢ (f ⁻¹' F)) ≤ volume F
  rw [← hf.measure_preimage hF.nullMeasurableSet]
  exact hμ _ (hf.measurable hF)

private theorem weighted_turn_pointwise {ε weight : ℝ} (hε : 0 < ε) (hw : 1 ≤ weight)
    {a b s t : ℝ} {k : Turns.TurnKind} (z w : Turns.TwoTorus) :
    let m := Turns.Move.turn a b s t k
    let H := (rect a b s t).indicator (fun _ => Real.log (2 * weight))
    potential ε weight (onPairs m.map (z,w)) - potential ε weight (z,w) ≤
      Real.log (truncDist ε (m.map z) (m.map w) / truncDist ε z w) + (H z + H w) := by
  let m := Turns.Move.turn a b s t k
  let Z := rect a b s t
  let H := Z.indicator (fun _ => Real.log (2 * weight))
  change potential ε weight (onPairs m.map (z,w)) - potential ε weight (z,w) ≤
    Real.log (truncDist ε (m.map z) (m.map w) / truncDist ε z w) + (H z + H w)
  have hlog : 0 ≤ Real.log (2 * weight) := Real.log_nonneg (by linarith)
  have hd (u v : Turns.TwoTorus) : 0 < truncDist ε u v := hε.trans_le (le_max_right _ _)
  have hH (u : Turns.TwoTorus) : 0 ≤ H u :=
    Set.indicator_nonneg (fun _ _ => hlog) _
  have step : potential ε weight (onPairs m.map (z,w)) - potential ε weight (z,w) ≤
      Real.log (truncDist ε (m.map z) (m.map w) / truncDist ε z w) + Real.log (2 * weight) := by
    have hu := Real.log_le_log (weighted_pos hε (m.map z) (m.map w))
      (weighted_le_trunc hw (ε := ε) (m.map z) (m.map w))
    have hl := Real.log_le_log (hd z w) (trunc_le_weighted_mul hε hw z w)
    rw [Real.log_mul (by linarith : 2 * weight ≠ 0) (weighted_pos hε z w).ne'] at hl
    change Real.log (weighted ε weight (m.map z) (m.map w)) -
      Real.log (weighted ε weight z w) ≤ _
    rw [Real.log_div (hd _ _).ne' (hd _ _).ne']
    linarith
  by_cases hz : z ∈ Z
  · exact step.trans (by rw [show H z = _ from Set.indicator_of_mem hz _]; linarith [hH w])
  by_cases hz' : w ∈ Z
  · exact step.trans (by rw [show H w = _ from Set.indicator_of_mem hz' _]; linarith [hH z])
  · have e₁ : m.map z = z := turn_map_of_not_mem hz
    have e₂ : m.map w = w := turn_map_of_not_mem hz'
    change Real.log (weighted ε weight (m.map z) (m.map w)) -
      Real.log (weighted ε weight z w) ≤ _
    rw [e₁, e₂, sub_self, div_self (hd _ _).ne', Real.log_one, zero_add]
    exact add_nonneg (hH z) (hH w)

private theorem measure_fst_preimage_le {μ : Measure Pair} (hμ : MarginalsLe μ)
    {F : Set Turns.TwoTorus} (hF : MeasurableSet F) :
    μ.real (Prod.fst ⁻¹' F) ≤ volume.real F := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← Set.prod_univ]
  exact (hμ F hF).1

private theorem measure_snd_preimage_le {μ : Measure Pair} (hμ : MarginalsLe μ)
    {F : Set Turns.TwoTorus} (hF : MeasurableSet F) :
    μ.real (Prod.snd ⁻¹' F) ≤ volume.real F := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← Set.univ_prod]
  exact (hμ F hF).2

private theorem weighted_turn {ε weight : ℝ} (hε : 0 < ε) (he : ε < 1) (hw : 1 ≤ weight)
    {a b s t : ℝ} {k : Turns.TurnKind} (hv : (Turns.Move.turn a b s t k).Valid)
    {μ : Measure Pair} (hμ : MarginalsLe μ) :
    (∫ p, potential ε weight (onPairs (Turns.Move.turn a b s t k).map p) -
      potential ε weight p ∂μ) ≤ (10 + 2 * Real.log (2 * weight)) * max s t ^ 2 := by
  letI := finite_of_marginals hμ
  let m := Turns.Move.turn a b s t k
  let Z := rect a b s t
  let l := Real.log (2 * weight)
  let H := Z.indicator (fun _ => l)
  let u : Pair → ℝ := fun p => Real.log
    (truncDist ε (m.map p.1) (m.map p.2) / truncDist ε p.1 p.2)
  have mm := (Turns.Move.measurePreserving hv).measurable
  have ul : Integrable u μ := by
    have mu : Measurable u := ((measurable_truncDist_comp ε mm).div
      (measurable_truncDist_comp ε measurable_id)).log
    apply Integrable.of_bound mu.aestronglyMeasurable (Real.log (1 / ε))
    exact ae_of_all _ fun p => abs_log_div_truncDist_le hε he.le _ _ _ _
  have Zm := measurableSet_rect hv.1.2 hv.2.1.2 (a₁ := a) (a₂ := b)
  have left : Integrable (fun p : Pair => H p.1) μ :=
    (integrable_const l).indicator (measurable_fst Zm)
  have right : Integrable (fun p : Pair => H p.2) μ :=
    (integrable_const l).indicator (measurable_snd Zm)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith)
  have hs : volume.real Z ≤ max s t ^ 2 := by
    have := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hv.1.1.le hv.2.1.1.le)
      (volume_rect_le a b hv.1.1.le (s₂ := t))
    exact this.trans (by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hv.2.1.1.le
        (hv.1.1.le.trans (le_max_left _ _)))
  have ent : (∫ p : Pair, H p.1 + H p.2 ∂μ) ≤ 2 * l * max s t ^ 2 := by
    rw [integral_add left right]
    change (∫ p : Pair, (Prod.fst ⁻¹' Z).indicator (fun _ => l) p ∂μ) +
      (∫ p : Pair, (Prod.snd ⁻¹' Z).indicator (fun _ => l) p ∂μ) ≤ _
    rw [integral_indicator_const _ (measurable_fst Zm), integral_indicator_const _ (measurable_snd Zm)]
    simp only [smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_right ((measure_fst_preimage_le hμ Zm).trans hs) hl
    have h₂ := mul_le_mul_of_nonneg_right ((measure_snd_preimage_le hμ Zm).trans hs) hl
    linarith
  have inc := integral_mono
    ((potential_integrable hε he.le hw hμ mm).sub
      (potential_self_integrable hε he.le hw hμ))
    (ul.add (left.add right))
    (fun p => weighted_turn_pointwise (k := k) (a := a) (b := b) (s := s) (t := t) hε hw p.1 p.2)
  change (∫ p : Pair, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) ≤
    ∫ p : Pair, u p + (H p.1 + H p.2) ∂μ at inc
  have add_eq : (∫ p : Pair, u p + (H p.1 + H p.2) ∂μ) =
      (∫ p, u p ∂μ) + (∫ p : Pair, H p.1 + H p.2 ∂μ) := integral_add ul (left.add right)
  rw [add_eq] at inc
  have hb : (∫ p, u p ∂μ) ≤ 10 * max s t ^ 2 := turn_bound hε hv hμ
  change (∫ p : Pair, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) ≤
    (10 + 2 * l) * max s t ^ 2
  linarith

set_option maxHeartbeats 800000 in
private theorem shear_pointwise {ε weight : ℝ} (hε : 0 < ε) (hw : 1 ≤ weight)
    (g : ℝ → ℝ) (z w : Turns.TwoTorus) :
    let m := Turns.Move.shear g
    let δ := |g (rep 0 z.1) - g (rep 0 w.1)|
    potential ε weight (onPairs m.map (z,w)) - potential ε weight (z,w) ≤
      δ / (weight * max ε (dist z.1 w.1)) := by
  let m := Turns.Move.shear g
  let δ := |g (rep 0 z.1) - g (rep 0 w.1)|
  let d := weighted ε weight z w
  let q := max ε (dist z.1 w.1)
  have hp : 0 < weight := by linarith
  have hq : 0 < q := hε.trans_le (le_max_left _ _)
  have hd : 0 < d := weighted_pos hε _ _
  have hδ : 0 ≤ δ := abs_nonneg _
  have disty : dist (m.map z).2 (m.map w).2 ≤ dist z.2 w.2 + δ := by
    change dist (z.2 + ((g (rep 0 z.1) : ℝ) : UnitAddCircle))
      (w.2 + ((g (rep 0 w.1) : ℝ) : UnitAddCircle)) ≤ _
    refine (dist_add_add_le _ _ _ _).trans (add_le_add_right ?_ _)
    change dist (g (rep 0 z.1) : UnitAddCircle) (g (rep 0 w.1) : UnitAddCircle) ≤
      |g (rep 0 z.1) - g (rep 0 w.1)|
    exact dist_coe_le (g (rep 0 z.1)) (g (rep 0 w.1))
  have step : weighted ε weight (m.map z) (m.map w) ≤ d + δ / weight := by
    change max ε (max (dist z.1 w.1) (dist (m.map z).2 (m.map w).2 / weight)) ≤ _
    have hx : dist z.1 w.1 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have hy : dist z.2 w.2 / weight ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    have hinc : 0 ≤ δ / weight := div_nonneg hδ hp.le
    exact max_le ((show ε ≤ d from le_max_left _ _).trans (le_add_of_nonneg_right hinc))
      (max_le (hx.trans (le_add_of_nonneg_right hinc)) ((div_le_div_of_nonneg_right disty hp.le).trans
        (by rw [add_div]; linarith only [hy])))
  have quot : weighted ε weight (m.map z) (m.map w) / d ≤ 1 + δ / (weight * q) := by
    calc
      _ ≤ (d + δ / weight) / d := div_le_div_of_nonneg_right step hd.le
      _ = 1 + δ / (weight * d) := by rw [add_div, div_self hd.ne', div_div]
      _ ≤ _ := by
        gcongr
        exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  change Real.log (weighted ε weight (m.map z) (m.map w)) - Real.log d ≤ _
  rw [← Real.log_div (weighted_pos hε _ _).ne' hd.ne']
  refine (Real.log_le_log (div_pos (weighted_pos hε _ _) hd) quot).trans ?_
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + δ / (weight * q) by positivity)]

private theorem shear_arc_majorant {ε weight : ℝ} (hε : 0 < ε) (hw : 1 ≤ weight)
    {g : ℝ → ℝ} (hg : (Turns.Move.shear g).Valid) (z w : Turns.TwoTorus) :
    |g (rep 0 z.1) - g (rep 0 w.1)| / (weight * max ε (dist z.1 w.1)) ≤
      ∑ Γ ∈ arcs ε, {p : Turns.TwoTorus | inArc p.1 Γ}.indicator
        (fun _ => 4 * (eVariationOn g (Ico Γ.1 (Γ.1 + Γ.2))).toReal / (weight * Γ.2)) z := by
  classical
  obtain ⟨Γ, hΓ, hlen, hlen₁, hdiam, x, hx, y, hy, ex, ey⟩ := exists_arc hε z.1 w.1
  have hp : 0 < weight := by linarith
  have hq : 0 < max ε (dist z.1 w.1) := hε.trans_le (le_max_left _ _)
  let V := (eVariationOn g (Ico Γ.1 (Γ.1 + Γ.2))).toReal
  have var : |g (rep 0 z.1) - g (rep 0 w.1)| ≤ V := by
    rw [periodic_eq_of_coe_eq hg.1 ((coe_rep _ _).trans ex.symm),
      periodic_eq_of_coe_eq hg.1 ((coe_rep _ _).trans ey.symm)]
    exact abs_sub_le_eVariationOn (eVariationOn_Ico_ne_top hg.1 hg.2 hlen₁) hx hy
  let f (γ : ℝ × ℝ) := {p : Turns.TwoTorus | inArc p.1 γ}.indicator
    (fun _ => 4 * (eVariationOn g (Ico γ.1 (γ.1 + γ.2))).toReal / (weight * γ.2)) z
  have nonneg (γ : ℝ × ℝ) (hγ : γ ∈ arcs ε) : 0 ≤ f γ :=
    Set.indicator_nonneg (fun _ _ => by
      exact div_nonneg (by positivity) (mul_nonneg hp.le (arcs_snd_pos hγ).le)) _
  have hz : inArc z.1 Γ := ⟨x, hx, ex⟩
  change _ ≤ ∑ γ ∈ arcs ε, f γ
  refine le_trans ?_ (Finset.single_le_sum nonneg hΓ)
  dsimp only [f]
  rw [Set.indicator_of_mem (show z ∈ {p : Turns.TwoTorus | inArc p.1 Γ} from hz)]
  apply (div_le_div_of_nonneg_right var (by positivity)).trans
  rw [div_le_div_iff₀ (mul_pos hp hq) (mul_pos hp hlen)]
  have hmul := mul_le_mul_of_nonneg_left hdiam (show 0 ≤ V * weight by positivity)
  change V * (weight * Γ.2) ≤ _
  nlinarith only [hmul]

private theorem weighted_shear {ε : ℝ} (hε : 0 < ε) (he : ε < 1)
    {g : ℝ → ℝ} (hg : (Turns.Move.shear g).Valid)
    {μ : Measure Pair} (hμ : MarginalsLe μ) :
    let L := Real.log (1 / ε)
    (∫ p, potential ε (1 + L) (onPairs (Turns.Move.shear g).map p) -
      potential ε (1 + L) p ∂μ) ≤ 12 * (Turns.Move.shear g).shearCost := by
  classical
  letI := finite_of_marginals hμ
  let L := Real.log (1 / ε)
  let weight := 1 + L
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hw : 1 ≤ weight := by dsimp [weight]; linarith
  have hp : 0 < weight := by linarith
  let m := Turns.Move.shear g
  let v (Γ : ℝ × ℝ) := (eVariationOn g (Ico Γ.1 (Γ.1 + Γ.2))).toReal
  let F (Γ : ℝ × ℝ) := {z : Turns.TwoTorus | inArc z.1 Γ}
  let f (Γ : ℝ × ℝ) (p : Pair) := (F Γ).indicator (fun _ => 4 * v Γ / (weight * Γ.2)) p.1
  have fm (Γ : ℝ × ℝ) : MeasurableSet (F Γ) := measurable_fst (measurableSet_inArc Γ)
  have fi (Γ : ℝ × ℝ) : Integrable (f Γ) μ :=
    (integrable_const _).indicator (measurable_fst (fm Γ))
  have mass (Γ : ℝ × ℝ) (hΓ : Γ ∈ arcs ε) : volume.real (F Γ) ≤ Γ.2 := by
    have eq : F Γ = {x : UnitAddCircle | inArc x Γ} ×ˢ (univ : Set UnitAddCircle) := by
      ext p
      simp [F]
    rw [eq, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod]
    rw [UnitAddCircle.measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (arcs_snd_pos hΓ).le (volume_inArc_le Γ)
  have individual (Γ : ℝ × ℝ) (hΓ : Γ ∈ arcs ε) :
      (∫ p, f Γ p ∂μ) ≤ 4 / weight * v Γ := by
    have hlen := arcs_snd_pos hΓ
    change (∫ p : Pair, (Prod.fst ⁻¹' F Γ).indicator (fun _ => 4 * v Γ / (weight * Γ.2)) p ∂μ) ≤ _
    rw [integral_indicator_const _ (measurable_fst (fm Γ)), smul_eq_mul]
    calc
      _ ≤ Γ.2 * (4 * v Γ / (weight * Γ.2)) :=
        mul_le_mul_of_nonneg_right ((measure_fst_preimage_le hμ (fm Γ)).trans (mass Γ hΓ)) (by positivity)
      _ = _ := by field_simp
  have mm := (Turns.Move.measurePreserving hg).measurable
  change (∫ p, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) ≤ _
  have bound : (∫ p, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) ≤
      ∫ p, ∑ Γ ∈ arcs ε, f Γ p ∂μ := by
    apply integral_mono
      ((potential_integrable hε he.le hw hμ mm).sub
        (potential_self_integrable hε he.le hw hμ))
      (integrable_finsetSum _ fun Γ _ => fi Γ)
    intro p
    exact (shear_pointwise hε hw g p.1 p.2).trans (shear_arc_majorant hε hw hg p.1 p.2)
  rw [integral_finsetSum _ (fun Γ _ => fi Γ)] at bound
  have hscales := card_scales_le hε he
  have price := sum_arcs_variation_le hg ε
  have cost_nonneg : 0 ≤ m.shearCost := ENNReal.toReal_nonneg
  calc
    _ ≤ ∑ Γ ∈ arcs ε, ∫ p, f Γ p ∂μ := bound
    _ ≤ ∑ Γ ∈ arcs ε, 4 / weight * v Γ := Finset.sum_le_sum individual
    _ = 4 / weight * ∑ Γ ∈ arcs ε, v Γ := (Finset.mul_sum ..).symm
    _ ≤ 4 / weight * ((1 + 2 * ((scales ε).card : ℝ)) * m.shearCost) := by
      exact mul_le_mul_of_nonneg_left price (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 1 + 2 * ((scales ε).card : ℝ) ≤ 3 * weight by
        dsimp [weight]; linarith) cost_nonneg
      calc
        _ ≤ 4 / weight * (3 * weight * m.shearCost) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp; ring

set_option maxHeartbeats 800000 in
private theorem weighted_word {ε : ℝ} (hε : 0 < ε) (he : ε < 1) {ms : List Turns.Move}
    (hv : ∀ m ∈ ms, m.Valid) {μ : Measure Pair} (hμ : MarginalsLe μ) :
    let L := Real.log (1 / ε)
    let weight := 1 + L
    (∫ p, potential ε weight (onPairs (Turns.compose ms) p) - potential ε weight p ∂μ) ≤
      12 * Turns.shearCost ms + (10 + 2 * Real.log (2 * weight)) * Turns.turnCost ms := by
  let L := Real.log (1 / ε)
  let weight := 1 + L
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hw : 1 ≤ weight := by dsimp [weight]; linarith
  change (∫ p, potential ε weight (onPairs (Turns.compose ms) p) -
    potential ε weight p ∂μ) ≤ _
  induction ms generalizing μ with
  | nil =>
    simp [Turns.compose_nil, onPairs, Turns.shearCost, Turns.turnCost]
  | cons m ms ih =>
    have hm := hv m List.mem_cons_self
    have ht : ∀ n ∈ ms, n.Valid := fun n hn => hv n (List.mem_cons_of_mem _ hn)
    let μ' := μ.map (onPairs m.map)
    have hμ' : MarginalsLe μ' := map_marginals hμ (Turns.Move.measurePreserving hm)
    have hm_meas := (Turns.Move.measurePreserving hm).measurable
    have ht_meas := (Turns.measurePreserving_compose ht).measurable
    have eq : (∫ p, potential ε weight (onPairs (Turns.compose (m :: ms)) p) -
        potential ε weight p ∂μ) =
        (∫ p, potential ε weight (onPairs (Turns.compose ms) p) - potential ε weight p ∂μ') +
          (∫ p, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) := by
      let f (p : Pair) := potential ε weight (onPairs (Turns.compose ms) p) - potential ε weight p
      have hf : Integrable f μ' := (potential_integrable hε he.le hw hμ' ht_meas).sub
        (potential_self_integrable hε he.le hw hμ')
      have push : (∫ p, f p ∂μ') = ∫ p, f (onPairs m.map p) ∂μ :=
        integral_map (measurable_onPairs hm_meas).aemeasurable hf.aestronglyMeasurable
      change _ = (∫ p, f p ∂μ') + _
      rw [push]
      have summation :
          (∫ p, f (onPairs m.map p) ∂μ) +
            (∫ p, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) =
          ∫ p, f (onPairs m.map p) +
            (potential ε weight (onPairs m.map p) - potential ε weight p) ∂μ :=
        (integral_add ((potential_integrable hε he.le hw hμ
          (ht_meas.comp hm_meas)).sub (potential_integrable hε he.le hw hμ hm_meas))
          ((potential_integrable hε he.le hw hμ hm_meas).sub
            (potential_self_integrable hε he.le hw hμ))).symm
      rw [summation]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [f, onPairs, Turns.compose_cons]
      ring
    have one : (∫ p, potential ε weight (onPairs m.map p) - potential ε weight p ∂μ) ≤
        12 * m.shearCost + (10 + 2 * Real.log (2 * weight)) * m.turnCost := by
      cases m with
      | turn a b s t k =>
        simpa [Turns.Move.turnCost, Turns.Move.shearCost] using weighted_turn hε he hw hm hμ
      | shear g =>
        simpa only [Turns.Move.turnCost, mul_zero, add_zero] using weighted_shear hε he hm hμ
    have rest := ih ht hμ'
    rw [eq]
    simp only [Turns.shearCost, Turns.turnCost, List.map_cons, List.sum_cons] at rest ⊢
    linarith

/-- Theorem 1.2, with a scale cutoff independent of the mixing fraction. -/
theorem theorem_1_2 :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ κ ∈ Ioo 0 (1 / 2 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ η ∈ Icc 0 (κ / 8),
        ∀ ms : List Turns.Move, (∀ m ∈ ms, m.Valid) →
        ∀ E : Set Turns.TwoTorus, NullMeasurableSet E volume → Turns.Mixed E κ ε →
          volume.real ((Turns.compose ms '' Turns.stripes 1) ∆ E) ≤ η →
          c * κ * Chord.logScale ε ≤
            Turns.shearCost ms + (1 + Real.log (Chord.logScale ε)) * Turns.turnCost ms := by
  refine ⟨1 / 256, by norm_num, Real.exp (-32), Real.exp_pos _, ?_⟩
  intro κ hκ ε hε η hη ms hv E hE mix err
  let F := toMeasurable (volume : Measure Turns.TwoTorus) E
  have hF : MeasurableSet F := measurableSet_toMeasurable ..
  have eq : F =ᵐ[volume] E := hE.toMeasurable_ae_eq
  have mixF : Turns.Mixed F κ ε := by
    intro z
    rw [measureReal_congr ((EventuallyEq.refl _ _).inter eq)]
    exact mix z
  have errF : volume.real ((Turns.compose ms '' Turns.stripes 1) ∆ F) ≤ η := by
    rwa [measureReal_congr ((EventuallyEq.refl _ _).symmDiff eq)]
  clear hE mix err
  have hscale : ε < 1 / 8 := by
    refine hε.2.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp 32])
  let L := Chord.logScale ε
  let weight := 1 + L
  have hL : 32 ≤ L := by
    have h := Real.log_le_log hε.1 hε.2.le
    rw [Real.log_exp] at h
    change 32 ≤ Real.log (1 / ε)
    rw [one_div, Real.log_inv]
    linarith
  have hLpos : 0 < L := by linarith
  have hn : 1 ≤ weight := by dsimp [weight]; linarith
  let Ψ := Turns.compose (Turns.inverse ms)
  have hinv := Turns.valid_inverse hv
  have hΨ := Turns.measurePreserving_compose hinv
  have img : Turns.compose ms '' Turns.stripes 1 = Ψ ⁻¹' Turns.stripes 1 := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      change Turns.compose (Turns.inverse ms) (Turns.compose ms a) ∈ Turns.stripes 1
      rwa [Turns.compose_inverse_compose hv]
    · intro hz
      exact ⟨Ψ z, hz, Turns.compose_compose_inverse hv z⟩
  rw [img] at errF
  obtain ⟨μ, hμ, hm, hsep⟩ := TwoDirections.exists_separated_pairs hκ.1 hε.1 hscale hΨ hF mixF
    (errF.trans hη.2)
  letI := finite_of_marginals hμ
  have he : ε < 1 := by linarith
  have hwpos : 0 < weight := zero_lt_one.trans_le hn
  have hl16 : Real.log 16 ≤ 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_weight : Real.log weight ≤ 5 + weight / 32 - 1 := by
    have b := Real.log_le_sub_one_of_pos (show 0 < weight / 32 by positivity)
    rw [Real.log_div hwpos.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      Real.log_pow] at b
    norm_num at b
    linarith [Real.log_two_lt_d9]
  have low : L / 2 ≤ L - Real.log (16 * weight) := by
    rw [Real.log_mul (by norm_num) hwpos.ne']
    dsimp [weight] at hlog_weight
    linarith
  have lower : μ.real univ * (L / 2) ≤
      ∫ p, potential ε weight (onPairs Ψ p) - potential ε weight p ∂μ := by
    apply mass_mul_le_integral
      ((potential_integrable hε.1 he.le hn hμ hΨ.measurable).sub
        (potential_self_integrable hε.1 he.le hn hμ))
    filter_upwards [hsep] with p hp
    have start : weighted ε weight p.1 p.2 = ε :=
      le_antisymm ((weighted_le_trunc hn _ _).trans_eq hp.1) (le_max_left _ _)
    have out := (hp.2.trans (le_max_left _ _)).trans
      (trunc_le_weighted_mul hε.1 hn (Ψ p.1) (Ψ p.2))
    have dist : 1 / (16 * weight) ≤ weighted ε weight (Ψ p.1) (Ψ p.2) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [out]
    have ln := Real.log_le_log (by positivity : 0 < 1 / (16 * weight)) dist
    rw [one_div, Real.log_inv] at ln
    change L / 2 ≤ Real.log (weighted ε weight (Ψ p.1) (Ψ p.2)) -
      Real.log (weighted ε weight p.1 p.2)
    rw [start]
    have e : L = -Real.log ε := by simp [L, Chord.logScale, one_div, Real.log_inv]
    linarith
  have upper := weighted_word hε.1 he hinv hμ
  dsimp only at upper
  rw [Turns.shearCost_inverse, Turns.turnCost_inverse] at upper
  change (∫ p, potential ε weight (onPairs Ψ p) - potential ε weight p ∂μ) ≤
    12 * Turns.shearCost ms + (10 + 2 * Real.log (2 * weight)) * Turns.turnCost ms at upper
  have hlogL := Real.log_nonneg (show 1 ≤ L by linarith)
  have hco : 10 + 2 * Real.log (2 * weight) ≤ 16 * (1 + Real.log L) := by
    have b := Real.log_le_log (show 0 < 2 * weight by positivity) (show 2 * weight ≤ 4 * L by
      dsimp [weight]; linarith)
    rw [Real.log_mul (by norm_num) hLpos.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at b
    norm_num at b
    linarith [Real.log_two_lt_d9]
  have mlow := (mul_le_mul_of_nonneg_right hm (show 0 ≤ L / 2 by positivity)).trans (lower.trans upper)
  have hc := mul_le_mul_of_nonneg_right hco (Turns.TheoremOne.turnCost_nonneg ms)
  have hs := Turns.TheoremOne.shearCost_nonneg ms
  change 1 / 256 * κ * L ≤ _
  nlinarith only [mlow, hc, hs]

end Bressan.ShortPaper
