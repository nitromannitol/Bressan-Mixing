import Superexponential.ShiftFieldBase
import Superexponential.Smoothing.TorusArea

/-!
# Integrals over the unit cell as iterated integrals

For a bounded measurable function `h` of the first coordinate and a continuous function `g` of the
plane, `∫_{[0,1)²} h(p₀) g(p) dp = ∫₀¹ h(x) ∫₀¹ g(x, y) dy dx`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential

theorem integral_unitCell_mul {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C)
    {g : Plane → ℝ} (hg : Continuous g) :
    ∫ p in unitCell, h (p 0) * g p =
      ∫ x in (0 : ℝ)..1, h x * ∫ y in (0 : ℝ)..1, g (planePoint x y) := by
  let I := Ico (0 : ℝ) 1
  let G : ℝ × ℝ → ℝ := fun q => h q.1 * g (planePoint q.1 q.2)
  have hcoords : ∀ p : Plane, h (p 0) * g p = G (Smoothing.Shear.coords p) := by
    intro p
    change h (p 0) * g p = h (p 0) * g (planePoint (p 0) (p 1))
    rw [pt_eta]
  have transf := Smoothing.Shear.coords_preserves.setIntegral_preimage_emb
    Smoothing.Shear.coords.measurableEmbedding G (I ×ˢ I)
  simp_rw [← hcoords] at transf
  have hg' : Continuous (fun q : ℝ × ℝ => g (planePoint q.1 q.2)) := hg.comp continuous_pt
  have hint : IntegrableOn G (I ×ˢ I) (volume : Measure (ℝ × ℝ)) := by
    have h1 : IntegrableOn (fun q : ℝ × ℝ => g (planePoint q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hg'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 := h1.mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
    exact Integrable.bdd_mul (c := C) h2 (hm.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by simpa using hb q.1)
  rw [Smoothing.TorusArea.unitCell_eq, transf]
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hI : ∀ F : ℝ → ℝ, ∫ x in I, F x = ∫ x in (0 : ℝ)..1, F x := fun F => by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  rw [hI]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change ∫ y in I, h x * g (planePoint x y) = _
  rw [integral_const_mul, hI]

end Superexponential
