import Bressan.TwoDirectionsAreaMargins
import Bressan.TwoDirectionsMaximalSlices

/-! # The discarded maximal sets and graph strips -/

noncomputable section
open Set MeasureTheory Measure
open scoped ENNReal NNReal
namespace Bressan.TwoDirections

private theorem exceptions_from_slopes {a b : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a)
    (hb : LipschitzWith K b) (hav : ∀ u, Monotone (fun v => a (u,v)))
    (hbu : ∀ v, Antitone (fun u => b (u,v))) (hT : Integrable (partialV a))
    (hS : Integrable (fun p => -partialU b p)) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      volume D ≤ ENNReal.ofReal (8*∫ z, partialV a z) + ENNReal.ofReal (8*∫ z, -partialU b z) ∧
      ∀ p ∉ D, (∀ u, |b p-b (u,p.2)| ≤ |p.1-u|/4) ∧
        ∀ v, |a p-a (p.1,v)| ≤ |p.2-v|/4 := by
  let g (p : ℝ × ℝ) := -b p.swap
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := measurePreserving_swap
  have hg : LipschitzWith K g := (hb.comp (LipschitzWith.prod_snd.prodMk LipschitzWith.prod_fst)).neg
    |>.weaken (by simp)
  have hgm (u : ℝ) : Monotone fun v => g (u,v) := fun _ _ h => neg_le_neg (hbu _ h)
  have hd : partialV g =ᵐ[volume] (fun p => -partialU b p.swap) := by
    filter_upwards [hswap.quasiMeasurePreserving.ae (hb.ae_differentiableAt (μ := volume))] with p hp
    have hgd : fderiv ℝ g p = _ :=
      ((hp.hasFDerivAt.comp p (hasFDerivAt_snd.prodMk hasFDerivAt_fst)).neg).fderiv
    simp [partialV,hgd,partialU]
  have hgint : Integrable (partialV g) := (hswap.integrable_comp_of_integrable hS).congr hd.symm
  have heq : ∫ p, partialV g p = ∫ p, -partialU b p := (integral_congr_ae hd).trans
    (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (fun p => -partialU b p))
  let t : ℝ := 1/4
  have ht : 0 < t := by norm_num [t]
  let D := verticalUncenteredSlopeSet a t ∪ Prod.swap ⁻¹' verticalUncenteredSlopeSet g t
  have hm := measurableSet_verticalUncenteredSlopeSet hg.continuous t
  refine ⟨D, (measurableSet_verticalUncenteredSlopeSet ha.continuous t).union (measurable_swap hm), ?_, ?_⟩
  · apply (measure_union_le _ _).trans
    rw [hswap.measure_preimage hm.nullMeasurableSet]
    have h₁ := volume_verticalUncenteredSlopeSet_le ha hav hT ht
    have h₂ := volume_verticalUncenteredSlopeSet_le hg hgm hgint ht
    rw [heq] at h₂
    have hcoeff (x : ℝ) : 2*x/t = 8*x := by dsimp [t]; ring
    simpa only [hcoeff] using add_le_add h₁ h₂
  · intro p hp
    constructor
    · intro u
      by_cases he : u = p.1
      · simp [he]
      · have hn : ¬ t * |u-p.1| ≤ |g (p.2,u) - g p.swap| :=
          fun h => hp (Or.inr ⟨u,he,h⟩)
        have hlt := lt_of_not_ge hn
        dsimp [g,t] at hlt
        rw [neg_sub_neg, Prod.swap_swap, abs_sub_comm u] at hlt
        linarith
    · intro v
      by_cases he : v = p.2
      · simp [he]
      · have hn : ¬ t * |v-p.2| ≤ |a (p.1,v) - a p| :=
          fun h => hp (Or.inl ⟨v,he,h⟩)
        have hlt := lt_of_not_ge hn
        rw [abs_sub_comm (a _),abs_sub_comm v] at hlt
        dsimp [t] at hlt
        linarith

/-- A strip above and below the graph on a bounded interval. -/
private def graphStrip (f : ℝ → ℝ) (R η : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (-R) R ∧ |z.2 - f z.1| ≤ η}

private lemma graphStrip_measure {f : ℝ → ℝ} (hf : Measurable f) {R η : ℝ} (hR : 0 ≤ R) :
    MeasurableSet (graphStrip f R η) ∧ volume (graphStrip f R η) = ENNReal.ofReal (4*R*η) := by
  let φ (p : ℝ × ℝ) := (p.1,p.2 + -f p.1)
  have hp : MeasurePreserving φ volume volume := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => y + -f x) (measurable_snd.add (hf.comp measurable_fst).neg)
    (Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume _))
  have heq : graphStrip f R η = φ ⁻¹' (Icc (-R) R ×ˢ Icc (-η) η) := by
    ext p
    exact and_congr_right (fun _ => by simp [φ,abs_le,Set.mem_Icc,sub_eq_add_neg])
  have hm := (measurableSet_Icc (a := -R) (b := R)).prod (measurableSet_Icc (a := -η) (b := η))
  rw [heq]
  refine ⟨hp.measurable hm,?_⟩
  rw [hp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

namespace PlaneWord

private theorem exists_strip_set (w : PlaneWord) {η : ℝ} (hη : 0 < η) (U W : w.Centers)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      volume D ≤ ENNReal.ofReal (8 * R * η * ((w.length : ℝ) + (w.length : ℝ)^2)) ∧
      ∀ p ∈ (Icc (-R) R ×ˢ Icc (-R) R) \ D,
        (∀ i, η < |p.1 - w.rowGraph η W i p.2|) ∧
        (∀ j, η < |p.2 - w.colGraph η U j p.1|) ∧
        (∀ i j, η < |p.2 - W i j|) ∧ ∀ i j, η < |p.1 - U i j| := by
  let I := Fin w.length ⊕ (Fin w.length × Fin w.length)
  let F : I → ℝ → ℝ := Sum.elim (w.rowGraph η W) (fun i _ => U i.1 i.2)
  let G : I → ℝ → ℝ := Sum.elim (w.colGraph η U) (fun i _ => W i.1 i.2)
  have hf (i : I) : Measurable (F i) := by
    cases i with
    | inl i =>
      change Measurable fun v => w[i].cut - ∑ j, w.rowCoeff i j * ramp η (v-W i j)
      unfold ramp
      fun_prop
    | inr => exact measurable_const
  have hg (i : I) : Measurable (G i) := by
    cases i with
    | inl i =>
      change Measurable fun u => w[i].cut + ∑ j, w.colCoeff i j * ramp η (u-U j i)
      unfold ramp
      fun_prop
    | inr => exact measurable_const
  let D (i : I) : Set (ℝ × ℝ) := Prod.swap ⁻¹' graphStrip (F i) R η ∪ graphStrip (G i) R η
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := measurePreserving_swap
  refine ⟨⋃ i, D i, MeasurableSet.iUnion (fun i =>
    (measurable_swap (graphStrip_measure (hf i) (η := η) hR).1).union (graphStrip_measure (hg i) (η := η) hR).1),?_,?_⟩
  · have hvol (i : I) : volume (D i) ≤ ENNReal.ofReal (8*R*η) := by
      apply (measure_union_le _ _).trans
      rw [hsw.measure_preimage (graphStrip_measure (hf i) (η := η) hR).1.nullMeasurableSet,
        (graphStrip_measure (hf i) (η := η) hR).2,(graphStrip_measure (hg i) (η := η) hR).2,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc volume (⋃ i,D i) ≤ ∑ i, volume (D i) := measure_iUnion_fintype_le _ _
         _ ≤ ∑ _i : I, ENNReal.ofReal (8*R*η) := Finset.sum_le_sum (fun i _ => hvol i)
         _ = _ := by
           simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
           rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
           congr 1
           dsimp [I]
           simp [pow_two]; ring
  · intro p hp
    have hH (i : I) : η < |p.1 - F i p.2| :=
      lt_of_not_ge (fun h => hp.2 (mem_iUnion.mpr ⟨i,Or.inl ⟨hp.1.2,h⟩⟩))
    have hV (i : I) : η < |p.2 - G i p.1| :=
      lt_of_not_ge (fun h => hp.2 (mem_iUnion.mpr ⟨i,Or.inr ⟨hp.1.1,h⟩⟩))
    exact ⟨fun i => hH (.inl i), fun j => hV (.inl j),fun i j => hV (.inr (i,j)),
      fun i j => hH (.inr (i,j))⟩

/-- The two maximal inequalities and the four strip families (11) bound the exceptional area. -/
theorem exceptional_set_of_integrals (w : PlaneWord) {η : ℝ} (hη : 0 < η)
    {U W : w.Centers} (hw : w.Crossings η U W) {K : ℝ≥0} (ha : LipschitzWith K (w.verticalRamp η W))
    (hb : LipschitzWith K (w.horizontalRamp η U)) (hT : Integrable (partialV (w.verticalRamp η W)))
    (hS : Integrable (fun z => -partialU (w.horizontalRamp η U) z))
    (ht : ∫ z, partialV (w.verticalRamp η W) z ≤ 2*w.verticalMass*w.horizontalMass)
    (hs : ∫ z, -partialU (w.horizontalRamp η U) z ≤ 2*w.verticalMass*w.horizontalMass)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧
      volume D ≤ ENNReal.ofReal (32 * w.verticalMass * w.horizontalMass +
        8 * R * η * ((w.length : ℝ) + (w.length : ℝ)^2)) ∧
      ∀ p ∈ (Icc (-R) R ×ˢ Icc (-R) R) \ D, ∀ d > η, ∀ e > η,
        w.vertBand (w.parameterMap η U W p) d ≤
          w.verticalRamp η W (p.1 + 3*d, p.2) - w.verticalRamp η W (p.1 - 3*d, p.2) ∧
        w.horizBand (w.parameterMap η U W p) e ≤
          w.horizontalRamp η U (p.1, p.2 + 3*e) - w.horizontalRamp η U (p.1, p.2 - 3*e) := by
  have hV (u : ℝ) : Monotone (fun v => w.verticalRamp η W (u,v)) := by
    intro x y hxy
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (ramp_mono hη (sub_le_sub_left ((w.rowGraph_antitone hη W i) hxy) _)) (abs_nonneg _))
  have hH (v : ℝ) : Antitone (fun u => w.horizontalRamp η U (u,v)) := by
    intro x y hxy
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (ramp_mono hη (sub_le_sub_left ((w.colGraph_monotone hη U j) hxy) _)) (abs_nonneg _))
  obtain ⟨D,hmD,hvol,hD⟩ := exceptions_from_slopes ha hb hV hH hT hS
  obtain ⟨E,hmE,hvolE,hE⟩ := w.exists_strip_set hη U W R hR
  refine ⟨D ∪ E,hmD.union hmE,?_,?_⟩
  · have hconst : 0 ≤ 8*(2*w.verticalMass*w.horizontalMass) :=
      by positivity [w.verticalMass_nonneg,w.horizontalMass_nonneg]
    calc volume (D ∪ E) ≤ volume D + volume E := measure_union_le _ _
         _ ≤ _ := add_le_add hvol hvolE
         _ ≤ ENNReal.ofReal (8*(2*w.verticalMass*w.horizontalMass)) +
             ENNReal.ofReal (8*(2*w.verticalMass*w.horizontalMass)) +
             ENNReal.ofReal (8*R*η*((w.length:ℝ)+(w.length:ℝ)^2)) := by
               gcongr
         _ = _ := by rw [← ENNReal.ofReal_add hconst hconst,
                          ← ENNReal.ofReal_add (by positivity) (by positivity)]
                     congr 1; ring
  · intro p hp d hd e he
    obtain ⟨hu,hv⟩ := hD p (fun h => hp.2 (Or.inl h))
    obtain ⟨hrow,hcol,hW,hU⟩ := hE p ⟨hp.1,fun h => hp.2 (Or.inr h)⟩
    exact w.bands_le_ramp_increments hη hw p hrow hcol hW hU hu hv hd he

end PlaneWord
end Bressan.TwoDirections
