import Bressan.LipschitzArea
import Bressan.TwoDirectionsIncrementsDefs

/-! # The area of the image of the shear parametrization -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace Bressan.TwoDirections

/-- If the displacement in the first coordinate is nondecreasing on vertical lines, then the
parametrization with continuous bounded displacements is onto. -/
theorem surjective_add_sub_of_monotone (a b : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hbv : ∀ u, Monotone (fun v => b (u, v))) {A B : ℝ} (hA : ∀ z, a z ∈ Icc 0 A)
    (hB : ∀ z, b z ∈ Icc 0 B) :
    Function.Surjective (fun z : ℝ × ℝ => (z.1 + b z, z.2 - a z)) := by
  rintro ⟨p,q⟩
  classical
  have tilted (δ : ℝ) (hδ : 0 < δ) :
      ∃ u v, u + b (u,v) + δ*v = p ∧ v - a (u,v) = q := by
    let f (u v : ℝ) := u + b (u,v) + δ*v
    have mono (u : ℝ) : StrictMono (f u) := by
      intro x y hxy
      exact add_lt_add_of_le_of_lt (add_le_add_right ((hbv u) hxy.le) _)
        (mul_lt_mul_of_pos_left hxy hδ)
    have root (u : ℝ) : ∃ t, f u t = p := by
      apply intermediate_value_univ₂ (f := f u) (g := fun _ => p) (by dsimp [f]; fun_prop) continuous_const
        (a := (p-u-B)/δ) (b := (p-u)/δ)
      · dsimp only [f]
        field_simp [hδ.ne']
        nlinarith [(hB (u,(p-u-B)/δ)).2]
      · dsimp only [f]
        field_simp [hδ.ne']
        nlinarith [(hB (u,(p-u)/δ)).1]
    choose v hv using root
    have hcont (s : ℝ) : Continuous (fun u => f u s) := by dsimp [f]; fun_prop
    have hvc : Continuous v := by
      refine continuous_iff_continuousAt.mpr (fun u => tendsto_order.mpr ⟨?_,?_⟩)
      · intro t ht
        have hlt : f u t < p := (mono u ht).trans_eq (hv u)
        filter_upwards [((hcont t).continuousAt (x := u)).eventually_lt continuousAt_const hlt] with y hy
        exact (mono y).lt_iff_lt.mp (hy.trans_eq (hv y).symm)
      · intro t ht
        have hlt : p < f u t := (hv u).symm.trans_lt (mono u ht)
        filter_upwards [continuousAt_const.eventually_lt ((hcont t).continuousAt (x := u)) hlt] with y hy
        exact (mono y).lt_iff_lt.mp ((hv y).trans_lt hy)
    let l := p - B - δ*(q+A)
    let r := p - δ*q
    have lv : q+A ≤ v l := (mono l).le_iff_le.mp (by
      rw [hv l]; dsimp [f,l]; linarith [(hB (l,q+A)).2])
    have rv : v r ≤ q := (mono r).le_iff_le.mp (by
      rw [hv r]; dsimp [f,r]; linarith [(hB (r,q)).1])
    obtain ⟨u,hu⟩ := intermediate_value_univ r l (f := fun x => v x - a (x,v x))
      (by fun_prop) (show q ∈ Icc _ _ from ⟨by linarith [(hA (r,v r)).1], by linarith [(hA (l,v l)).2]⟩)
    exact ⟨u,v u,hv u,hu⟩
  let M := |q| + |A| + 1
  let K := Icc (p-B-M) (p+M) ×ˢ Icc q (q+A)
  let P (z : ℝ × ℝ) := (z.1 + b z, z.2 - a z)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hM : 0 < M := by dsimp [M]; positivity
  have hmem : (p,q) ∈ closure (P '' K) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min 1 (ε/(2*M))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨u,v,h₁,h₂⟩ := tilted δ hδ
    have hv : |v| ≤ |q| + |A| := by
      have := hA (u,v)
      rw [abs_le]
      constructor <;> linarith [this.1,this.2,neg_abs_le q,le_abs_self q,le_abs_self A]
    have hδM : |δ*v| ≤ M := by
      rw [abs_mul, abs_of_pos hδ]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (ε/(2*M))) (abs_nonneg v)]
    have hδE : |δ*v| < ε := by
      rw [abs_mul, abs_of_pos hδ]
      have := (le_div_iff₀ (by positivity : 0 < 2*M)).mp (min_le_right (1 : ℝ) (ε/(2*M)))
      nlinarith [mul_le_mul_of_nonneg_left (show |v| ≤ M by dsimp [M]; linarith) hδ.le]
    refine ⟨P (u,v), ⟨(u,v), ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,rfl⟩, ?_⟩
    · linarith [(hB (u,v)).2,(abs_le.mp hδM).2]
    · linarith [(hB (u,v)).1,(abs_le.mp hδM).1]
    · linarith [(hA (u,v)).1]
    · linarith [(hA (u,v)).2]
    · dsimp [P]
      rw [Prod.dist_eq, h₂, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        show p - (u+b (u,v)) = δ*v by linarith]
      exact hδE
  exact (hK.image hP).isClosed.closure_subset hmem |>.imp (fun z hz => hz.2)

/-- The determinant of a map of the plane in the two coordinate directions. -/
theorem det_plane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The image estimate at the end of Section 4.2, for nonnegative primary derivatives
and transverse derivatives of opposite signs. -/
theorem measure_image_add_sub_le {a b : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a)
    (hb : LipschitzWith K b)
    (hsign : ∀ᵐ z, 0 ≤ partialU a z ∧ 0 ≤ partialV a z ∧ partialU b z ≤ 0 ∧ 0 ≤ partialV b z)
    (hT : Integrable (partialV a)) (hS : Integrable (fun z => -partialU b z))
    (hJ : Integrable (jacobianDensity a b)) (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) :
    volume ((fun z => (z.1 + b z, z.2 - a z)) '' D) ≤
      volume D + ENNReal.ofReal ((∫ z, partialV a z) + (∫ z, -partialU b z) +
        ∫ z, jacobianDensity a b z) := by
  let P (z : ℝ × ℝ) := (z.1 + b z, z.2 - a z)
  let err (z : ℝ × ℝ) := partialV a z + (-partialU b z) + jacobianDensity a b z
  have hlip : LipschitzWith _ P :=
    (LipschitzWith.prod_fst.add hb).prodMk (LipschitzWith.prod_snd.sub ha)
  have hdet : ∀ᵐ z, |(fderiv ℝ P z).det| ≤ 1 + err z := by
    filter_upwards [ha.ae_differentiableAt (μ := volume), hb.ae_differentiableAt (μ := volume),hsign]
      with z haz hbz h
    have hd : (fderiv ℝ P z).det = 1 + partialU b z - partialV a z + jacobianDensity a b z := by
      have hP := ((hasFDerivAt_fst.add hbz.hasFDerivAt).prodMk (hasFDerivAt_snd.sub haz.hasFDerivAt))
      rw [show fderiv ℝ P z = _ from hP.fderiv, det_plane]
      simp [partialU, partialV, jacobianDensity]
      ring
    have hJz : 0 ≤ jacobianDensity a b z := sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos h.2.1 h.2.2.1).trans (mul_nonneg h.1 h.2.2.2))
    rw [hd, abs_le]
    dsimp [err]
    constructor <;> linarith [h.2.1,h.2.2.1]
  have herr : Integrable err := (hT.add hS).add hJ
  have hnonneg : 0 ≤ᵐ[volume] err := hsign.mono fun z h => by
    dsimp [err, jacobianDensity]
    nlinarith [mul_nonneg h.1 h.2.2.2, mul_nonpos_of_nonneg_of_nonpos h.2.1 h.2.2.1]
  calc volume (P '' D) ≤ ∫⁻ z in D, ENNReal.ofReal |(fderiv ℝ P z).det| :=
         Bressan.addHaar_image_le_lintegral_abs_det_of_lipschitz volume hlip hD
       _ ≤ ∫⁻ z in D, 1 + ENNReal.ofReal (err z) := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_of_ae hdet,ae_restrict_of_ae hnonneg] with z hz he
         simpa [ENNReal.ofReal_add zero_le_one he] using ENNReal.ofReal_le_ofReal hz
       _ = volume D + ∫⁻ z in D, ENNReal.ofReal (err z) := by
         rw [lintegral_add_left measurable_const]
         simp
       _ ≤ volume D + ∫⁻ z, ENNReal.ofReal (err z) := add_le_add_right (setLIntegral_le_lintegral _ _) _
       _ = _ := by
         rw [← ofReal_integral_eq_lintegral_ofReal herr hnonneg]
         congr 2
         exact (integral_add (hT.add hS) hJ).trans (by simp only [Pi.add_apply]; rw [integral_add hT hS])

end Bressan.TwoDirections
