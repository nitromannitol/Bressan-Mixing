import Bressan.TwoDirectionsAreaParameter
import Bressan.TwoDirectionsAreaGraphs

/-! # Coordinates for a pair of crossing graphs -/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal
namespace Bressan.TwoDirections

/-- Distances in the coordinate directions from the two graphs. -/
def crossingCoords (F G : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1-F z.2,z.2-G z.1)

/-- In coordinates `(p,q)`, the equation for `v` is `v-G(p+F(v))=q`. Its left side is strictly
increasing, and its increments dominate those of the identity. -/
lemma crossingCoords_bijective {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (ha : Antitone F) (hm : Monotone G) : Function.Bijective (crossingCoords F G) := by
  let f (p v : ℝ) := v-G (p+F v)
  have hinc (p : ℝ) : StrictMono (f p) := by
    intro x y h
    dsimp only [f]
    linarith [hm (add_le_add_right (ha h.le) p)]
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ heq
    obtain ⟨hp,hq⟩ := Prod.mk.inj heq
    change x - F y = u - F v at hp
    change y - G x = v - G u at hq
    have hy : y = v := (hinc (x - F y)).injective (by
      dsimp only [f]
      rwa [sub_add_cancel,show x-F y+F v = u by linarith])
    exact Prod.ext (by simpa [hy] using hp) hy
  · rintro ⟨p,q⟩
    let c := q+G (p+F 0)
    let l := min 0 c
    let r := max 0 c
    have hl := hm (add_le_add_right (ha (min_le_left 0 c)) p)
    have hr := hm (add_le_add_right (ha (le_max_left 0 c)) p)
    obtain ⟨v,hv⟩ := intermediate_value_univ l r (f := f p) (by dsimp [f]; fun_prop)
      (show q ∈ Icc _ _ from ⟨by dsimp [f,l]; linarith [min_le_right 0 c],
                            by dsimp [f,r]; linarith [le_max_right 0 c]⟩)
    exact ⟨(p+F v,v),Prod.ext (by simp [crossingCoords]) hv⟩

private abbrev firstLinear (r : ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ - r • ContinuousLinearMap.snd ℝ ℝ ℝ
private abbrev secondLinear (s : ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ

private lemma hasFDerivAt_rowOffset {F : ℝ → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ F z.2) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1-F p.2) (firstLinear (deriv F z.2)) z :=
  hasFDerivAt_fst.fun_sub (hf.hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd)

private lemma hasFDerivAt_colOffset {G : ℝ → ℝ} {z : ℝ × ℝ} (hg : DifferentiableAt ℝ G z.1) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2-G p.1) (secondLinear (deriv G z.1)) z :=
  hasFDerivAt_snd.fun_sub (hg.hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst)

/-- The density in crossing coordinates has mass equal to the product of the two marginal
integrals. -/
lemma integral_crossingCoords_product {F G φ ψ : ℝ → ℝ} {K L : ℝ≥0} (hF : LipschitzWith K F)
    (hG : LipschitzWith L G) (ha : Antitone F) (hm : Monotone G) (hφ : Integrable φ) (hψ : Integrable ψ) :
    let g (p : ℝ × ℝ) := (1-deriv F p.2 * deriv G p.1) * (φ (p.1-F p.2)*ψ (p.2-G p.1))
    Integrable g ∧ (∫ p, g p) = (∫ x, φ x) * ∫ y, ψ y := by
  let T := crossingCoords F G
  have hL : LipschitzWith _ T :=
    (LipschitzWith.prod_fst.sub (hF.comp LipschitzWith.prod_snd)).prodMk
      (LipschitzWith.prod_snd.sub (hG.comp LipschitzWith.prod_fst))
  have hdet : ∀ᵐ p, |(fderiv ℝ T p).det| = 1-deriv F p.2*deriv G p.1 := by
    filter_upwards [quasiMeasurePreserving_snd.ae (hF.ae_differentiableAt (μ := volume)),
      quasiMeasurePreserving_fst.ae (hG.ae_differentiableAt (μ := volume))] with p hf hg
    have hd := (hasFDerivAt_rowOffset (z := p) hf).prodMk (hasFDerivAt_colOffset (z := p) hg)
    rw [show fderiv ℝ T p = _ from hd.fderiv,det_plane]
    have hsign := mul_nonpos_of_nonpos_of_nonneg (ha.deriv_nonpos (x := p.2)) (hm.deriv_nonneg (x := p.1))
    simp [firstLinear,secondLinear,abs_of_nonneg (show 0 ≤ 1-deriv F p.2*deriv G p.1 by linarith)]
  obtain ⟨hi,he⟩ := Bressan.integrable_integral_abs_det_of_lipschitz_bijective volume hL
    (crossingCoords_bijective hF.continuous hG.continuous ha hm) (hφ.mul_prod hψ)
  have h : (fun p => |(fderiv ℝ T p).det| * (φ (p.1-F p.2)*ψ (p.2-G p.1))) =ᵐ[volume]
      fun p => (1-deriv F p.2*deriv G p.1) * (φ (p.1-F p.2)*ψ (p.2-G p.1)) :=
    hdet.mono (fun p hp => congrArg (fun t => t * (φ (p.1-F p.2)*ψ (p.2-G p.1))) hp)
  exact ⟨hi.congr h,(integral_congr_ae h.symm).trans (he.trans (integral_prod_mul φ ψ))⟩

/-- The ramp across the graph `u=F(v)`. -/
def rowDecision (η : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) := ramp η (p.1-F p.2)

/-- The ramp across the graph `v=G(u)`. -/
def colDecision (η : ℝ) (G : ℝ → ℝ) (p : ℝ × ℝ) := ramp η (p.2-G p.1)

lemma rowDecision_lipschitz {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∃ L : ℝ≥0, LipschitzWith L (rowDecision η F) :=
  ⟨_,(ramp_lipschitz hη).comp (LipschitzWith.prod_fst.sub (hF.comp LipschitzWith.prod_snd))⟩

lemma colDecision_lipschitz {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∃ L : ℝ≥0, LipschitzWith L (colDecision η G) :=
  ⟨_,(ramp_lipschitz hη).comp (LipschitzWith.prod_snd.sub (hG.comp LipschitzWith.prod_fst))⟩

private lemma measurePreserving_colOffset {G : ℝ → ℝ} (hg : Measurable G) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2-G z.1)) volume volume :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => y-G x)
    (measurable_snd.sub (hg.comp measurable_fst)) (Eventually.of_forall fun x => (measurePreserving_sub_right volume (G x)).map_eq)

lemma ae_partial_rowDecision {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∀ᵐ p, partialU (rowDecision η F) p = deriv (ramp η) (p.1-F p.2) ∧
      partialV (rowDecision η F) p = -(deriv (ramp η) (p.1-F p.2) * deriv F p.2) := by
  have hπ : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1-F p.2) volume volume :=
    quasiMeasurePreserving_snd.comp ((measurePreserving_colOffset hF.continuous.measurable).comp
      measurePreserving_swap).quasiMeasurePreserving
  filter_upwards [hπ.ae ((ramp_lipschitz hη).ae_differentiableAt (μ := volume)),
    quasiMeasurePreserving_snd.ae (hF.ae_differentiableAt (μ := volume))] with p hr hf
  have hd := hr.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_rowOffset (z := p) hf)
  rw [partialU,partialV, show fderiv ℝ (rowDecision η F) p = _ from hd.fderiv]
  simp [firstLinear]

lemma ae_partial_colDecision {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∀ᵐ p, partialU (colDecision η G) p = -(deriv (ramp η) (p.2-G p.1) * deriv G p.1) ∧
      partialV (colDecision η G) p = deriv (ramp η) (p.2-G p.1) := by
  have hπ : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.2-G p.1) volume volume :=
    quasiMeasurePreserving_snd.comp (measurePreserving_colOffset hG.continuous.measurable).quasiMeasurePreserving
  filter_upwards [hπ.ae ((ramp_lipschitz hη).ae_differentiableAt (μ := volume)),
    quasiMeasurePreserving_fst.ae (hG.ae_differentiableAt (μ := volume))] with p hr hg
  have hd := hr.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_colOffset (z := p) hg)
  rw [partialU,partialV, show fderiv ℝ (colDecision η G) p = _ from hd.fderiv]
  simp [secondLinear]

end Bressan.TwoDirections
