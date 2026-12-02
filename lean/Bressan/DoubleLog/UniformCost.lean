import Bressan.DoubleLog.Poincare
import Bressan.Action
import Bressan.SpeedRescale
import Bressan.SpeedFlows
import Bressan.PlaneODE
import Bressan.PlaneODEVariation
import Bressan.RepairFlowColor
import Bressan.ChordMixing

/-! # A uniform lower bound on the cost of mixing (Step 3 of the proof of Theorem 1)

* `torus_poincare`: `‖f - f̄‖_{L¹(𝕋²)} ≤ √2 ‖Df‖_{L¹(𝕋²)}` for a periodic `C¹` field `f`.
* `uniform_cost`: if `0 < ε < 1/16` and the final color of `X` is `1/4`-mixed at scale `ε`, then
  `5·10⁻⁵ ≤ cost X`.

We do not reduce to a velocity of mean zero: with `v̄(t)` the mean of the velocity and `a = ∫₀¹ v̄`,
the map `F z = X₁ z - a` moves points by at most `∫₀¹ |b(t, X_t z) - v̄(t)| dt`, which is controlled by
`torus_poincare`. The elementary inequality `torus_poincare` (go horizontally, then vertically) replaces
the inequality of Acosta and Durán used in the paper; it gives `cost ≥ π²/(2¹⁷ √2) > 5.3·10⁻⁵`.
(The segments used there lie in `[0,1]²`, so the periodicity hypothesis of `torus_poincare` is not
needed; it is kept so that the statement is the one of the task.)

Outline of `uniform_cost`: `integral_recentered_sub_le` bounds `∫_cell |F z - z|` by `√2 · cost X`
(FTC along trajectories, `lintegral_cell_comp` for the measure preserving equivariant maps `X_t`,
and `torus_poincare`); `area_halfBand_diff_ge` packs `⌊1/(2ε)⌋⌊1/(4ε)⌋` disks of radius `ε` in the
half-band, each losing a quarter of its area outside `F(halfBand)`; `volume_diff_image_eq` turns the
area of `halfBand \ F(halfBand)` into that of `{z ∈ halfBand | F z ∉ halfBand}`, and a point of the
latter is either within `π/512` of the boundary of the half-band or moved by at least `π/512`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff Interval

namespace Bressan.DoubleLog

/-! ## Coordinates on the plane -/

/-- The point `(a, b)` of the plane. -/
def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

theorem coords_symm (q : ℝ × ℝ) : Shear.coords.symm q = pt q.1 q.2 := rfl

theorem pt_eq (a b : ℝ) : pt a b = a • e₁ + b • e₂ := by
  ext i; fin_cases i <;> simp [pt, e₁, e₂]

theorem pt_add_smul_e₁ (a b s : ℝ) : pt a b + s • e₁ = pt (a + s) b := by
  rw [pt_eq, pt_eq]; module

theorem pt_add_smul_e₂ (a b s : ℝ) : pt a b + s • e₂ = pt a (b + s) := by
  rw [pt_eq, pt_eq]; module

theorem continuous_pt : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) := by
  change Continuous (fun q : ℝ × ℝ => WithLp.toLp 2 (![q.1, q.2] : Fin 2 → ℝ))
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi; intro i; fin_cases i <;> fun_prop

/-- Integrals over the unit cell are integrals over the closed unit square. -/
theorem integral_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Plane → E) :
    ∫ p in unitCell, G p = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G (pt q.1 q.2) := by
  let I := Ico (0:ℝ) 1
  have cell : unitCell = Shear.coords ⁻¹' (I ×ˢ I) := by
    ext p
    change (∀ i : Fin 2, p i ∈ I) ↔ p 0 ∈ I ∧ p 1 ∈ I
    exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by fin_cases i <;> tauto⟩
  have ht := Shear.coords_preserves.setIntegral_preimage_emb Shear.coords.measurableEmbedding
    (fun q => G (Shear.coords.symm q)) (I ×ˢ I)
  simp only [MeasurableEquiv.symm_apply_apply] at ht
  rw [cell, ht]
  change (∫ q in I ×ˢ I, G (pt q.1 q.2) ∂volume.prod volume) =
    ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G (pt q.1 q.2) ∂volume.prod volume
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  simp only [I, restrict_Ico_eq_restrict_Icc]

/-! ## The Poincaré inequality on the torus -/

/-- Along a line, for `0 ≤ a ≤ b ≤ 1`: `|f(p + b v) - f(p + a v)| ≤ ∫₀¹ |∂_v f (p + s v)| ds`. -/
theorem norm_sub_le_integral_line_aux {f : Plane → Plane} (hf : ContDiff ℝ 1 f) (p v : Plane)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ‖f (p + b • v) - f (p + a • v)‖ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (p + s • v) v‖ := by
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f (p + s • v) v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => p + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s h1
  have hcont : Continuous (fun s : ℝ => fderiv ℝ f (p + s • v) v) :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hcont.norm.intervalIntegrable _ _)

/-- Along a line, for `a, b ∈ [0, 1]`. -/
theorem norm_sub_le_integral_line {f : Plane → Plane} (hf : ContDiff ℝ 1 f) (p v : Plane)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖f (p + b • v) - f (p + a • v)‖ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (p + s • v) v‖ := by
  rcases le_total a b with hab | hab
  · exact norm_sub_le_integral_line_aux hf p v hab ha.1 hb.2
  · rw [norm_sub_rev]
    exact norm_sub_le_integral_line_aux hf p v hab hb.1 ha.2

/-- The mean over the first variable of `|∂₁ f|` on the horizontal line at height `b`. -/
def hMean (f : Plane → Plane) (b : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (pt s b) e₁‖

/-- The mean over the second variable of `|∂₂ f|` on the vertical line at abscissa `a`. -/
def vMean (f : Plane → Plane) (a : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (pt a s) e₂‖

/-- Go from `x = (a, b)` horizontally to `(a', b)`, then vertically to `y = (a', b')`. -/
theorem norm_sub_le_hMean_add_vMean {f : Plane → Plane} (hf : ContDiff ℝ 1 f) {a b a' b' : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖f (pt a b) - f (pt a' b')‖ ≤ hMean f b + vMean f a' := by
  have h1 : ‖f (pt a b) - f (pt a' b)‖ ≤ hMean f b := by
    have := norm_sub_le_integral_line hf (pt 0 b) e₁ ha' ha
    simpa [hMean, pt_add_smul_e₁] using this
  have h2 : ‖f (pt a' b) - f (pt a' b')‖ ≤ vMean f a' := by
    have := norm_sub_le_integral_line hf (pt a' 0) e₂ hb' hb
    simpa [vMean, pt_add_smul_e₂] using this
  calc ‖f (pt a b) - f (pt a' b')‖
      = ‖(f (pt a b) - f (pt a' b)) + (f (pt a' b) - f (pt a' b'))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)


/-! ### Integrals over the closed unit square -/

theorem integrableOn_box {E : Type*} [NormedAddCommGroup E] {φ : ℝ × ℝ → E} (hφ : Continuous φ) :
    IntegrableOn φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on the closed unit square. -/
theorem integral_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ × ℝ → E}
    (hφ : Continuous φ) :
    ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, φ (a, b) := by
  have h := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) φ
    (s := Icc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1) (integrableOn_box hφ)
  change ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q ∂volume.prod volume = _ at h
  change ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q ∂volume.prod volume = _
  rw [h]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- Fubini on the closed unit square, other order. -/
theorem integral_box' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ × ℝ → E}
    (hφ : Continuous φ) :
    ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q =
      ∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, φ (a, b) := by
  have h := integrableOn_box hφ
  change ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q ∂volume.prod volume = _
  rw [← Measure.prod_restrict, integral_prod_symm]
  · simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  · rw [Measure.prod_restrict]; exact h

theorem volume_box : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem volume_real_box : volume.real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.real, volume_box]; simp

theorem integrableOn_box_const {E : Type*} [NormedAddCommGroup E] (c : E) :
    IntegrableOn (fun _ : ℝ × ℝ => c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  integrableOn_box continuous_const

theorem continuous_hMean {f : Plane → Plane} (hf : ContDiff ℝ 1 f) : Continuous (hMean f) := by
  have hc : Continuous (fun q : ℝ × ℝ => ‖fderiv ℝ f (pt q.2 q.1) e₁‖) :=
    (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_pt.comp (continuous_snd.prodMk continuous_fst))).clm_apply continuous_const).norm
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun b s =>
    ‖fderiv ℝ f (pt s b) e₁‖) hc 0 1

theorem continuous_vMean {f : Plane → Plane} (hf : ContDiff ℝ 1 f) : Continuous (vMean f) := by
  have hc : Continuous (fun q : ℝ × ℝ => ‖fderiv ℝ f (pt q.1 q.2) e₂‖) :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_pt).clm_apply continuous_const).norm
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun a s =>
    ‖fderiv ℝ f (pt a s) e₂‖) hc 0 1

/-- The distance from `f(x)` to the mean of `f` is at most `A(x₂) + ∫ B`. -/
theorem norm_sub_mean_le {f : Plane → Plane} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖f (pt a b) - ∫ p in unitCell, f p‖ ≤ hMean f b + ∫ a' in (0 : ℝ)..1, vMean f a' := by
  have hφ : Continuous (fun q : ℝ × ℝ => f (pt q.1 q.2)) := hf.continuous.comp continuous_pt
  have hint := integrableOn_box hφ
  have hconst := integrableOn_box_const (f (pt a b))
  rw [integral_cell]
  have h1 : f (pt a b) - ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (pt q.1 q.2) =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (f (pt a b) - f (pt q.1 q.2)) := by
    rw [integral_sub hconst hint, setIntegral_const, volume_real_box, one_smul]
  rw [h1]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hvc : Continuous (fun q : ℝ × ℝ => vMean f q.1) := (continuous_vMean hf).comp continuous_fst
  have hrhs : ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (hMean f b + vMean f q.1) =
      hMean f b + ∫ a' in (0 : ℝ)..1, vMean f a' := by
    rw [integral_add (integrableOn_box_const (hMean f b)) (integrableOn_box hvc),
      setIntegral_const, volume_real_box, one_smul, integral_box hvc]
    simp
  rw [← hrhs]
  refine setIntegral_mono_on ((hconst.sub hint).norm) ((integrableOn_box_const _).add (integrableOn_box hvc))
    (measurableSet_Icc.prod measurableSet_Icc) ?_
  rintro ⟨a', b'⟩ ⟨ha', hb'⟩
  exact norm_sub_le_hMean_add_vMean hf ha hb' ha' hb

theorem norm_add_le_sqrt_two_mul_gradientSize (L : Plane →L[ℝ] Plane) :
    ‖L e₁‖ + ‖L e₂‖ ≤ Real.sqrt 2 * gradientSize L := by
  unfold gradientSize
  rw [← Real.sqrt_mul (by norm_num), Fin.sum_univ_two]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = e₁ := rfl
  have h2 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = e₂ := rfl
  rw [h1, h2]
  nlinarith [sq_nonneg (‖L e₁‖ - ‖L e₂‖)]

/-- `‖f - f̄‖_{L¹(𝕋²)} ≤ √2 ‖Df‖_{L¹(𝕋²)}` for a periodic `C¹` field. -/
theorem torus_poincare {f : Plane → Plane} (hf : ContDiff ℝ 1 f)
    (_hper : ∀ p k, f (p + lattice k) = f p) :
    ∫ p in unitCell, ‖f p - ∫ q in unitCell, f q‖ ≤
      Real.sqrt 2 * ∫ p in unitCell, gradientSize (fderiv ℝ f p) := by
  set C := ∫ a' in (0 : ℝ)..1, vMean f a' with hC
  set fbar := ∫ q in unitCell, f q with hfbar
  have hcD := hf.continuous_fderiv one_ne_zero
  have hD1 : Continuous (fun q : ℝ × ℝ => ‖fderiv ℝ f (pt q.1 q.2) e₁‖) :=
    ((hcD.comp continuous_pt).clm_apply continuous_const).norm
  have hD2 : Continuous (fun q : ℝ × ℝ => ‖fderiv ℝ f (pt q.1 q.2) e₂‖) :=
    ((hcD.comp continuous_pt).clm_apply continuous_const).norm
  have hgs : Continuous (fun q : ℝ × ℝ => gradientSize (fderiv ℝ f (pt q.1 q.2))) :=
    Concatenation.gradientSize_cont.comp (hcD.comp continuous_pt)
  have hhm : Continuous (fun q : ℝ × ℝ => hMean f q.2) := (continuous_hMean hf).comp continuous_snd
  have hmean : Continuous (fun q : ℝ × ℝ => ‖f (pt q.1 q.2) - fbar‖) :=
    ((hf.continuous.comp continuous_pt).sub continuous_const).norm
  rw [integral_cell (fun p => ‖f p - fbar‖), integral_cell (fun p => gradientSize (fderiv ℝ f p))]
  calc ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖f (pt q.1 q.2) - fbar‖
      ≤ ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (hMean f q.2 + C) := by
        refine setIntegral_mono_on (integrableOn_box hmean)
          ((integrableOn_box hhm).add (integrableOn_box_const _))
          (measurableSet_Icc.prod measurableSet_Icc) ?_
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact norm_sub_mean_le hf ha hb
    _ = (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ f (pt q.1 q.2) e₁‖) +
        ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ f (pt q.1 q.2) e₂‖ := by
        rw [integral_add (integrableOn_box hhm) (integrableOn_box_const _), setIntegral_const,
          volume_real_box, one_smul, integral_box hhm, integral_box' hD1, integral_box hD2]
        simp [hMean, vMean, hC]
    _ = ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ f (pt q.1 q.2) e₁‖ + ‖fderiv ℝ f (pt q.1 q.2) e₂‖) :=
        (integral_add (integrableOn_box hD1) (integrableOn_box hD2)).symm
    _ ≤ ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        Real.sqrt 2 * gradientSize (fderiv ℝ f (pt q.1 q.2)) := by
        refine setIntegral_mono_on ((integrableOn_box hD1).add (integrableOn_box hD2))
          (integrableOn_box (continuous_const.mul hgs))
          (measurableSet_Icc.prod measurableSet_Icc) ?_
        rintro ⟨a, b⟩ _
        exact norm_add_le_sqrt_two_mul_gradientSize _
    _ = _ := integral_const_mul _ _

/-! ## Invariance of cell integrals of periodic functions -/

/-- If `F` is equivariant and measure preserving and `φ` is periodic, then the integral of `φ ∘ F`
over the unit cell is the integral of `φ`. It is the version for functions of
`Bressan.Speed.Rescale.cell_invariant`. -/
theorem lintegral_cell_comp {F : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (hequiv : ∀ p k, F (p + lattice k) = F p + lattice k) {φ : Plane → ℝ≥0∞}
    (hφ : Measurable φ) (hper : ∀ p k, φ (p + lattice k) = φ p) :
    ∫⁻ z in unitCell, φ (F z) = ∫⁻ z in unitCell, φ z := by
  open Bressan.Repair Bressan.Speed.Rescale in
  let φ' : Torus → ℝ≥0∞ := fun x => φ (lift x)
  have hφ'm : Measurable φ' := hφ.comp lift_measurable
  have hφeq : ∀ p, φ p = φ' (project p) := by
    intro p
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq (project_lift (project p))
    change φ p = φ (lift (project p))
    rw [hk, hper]
  have hG : MeasurePreserving (fun z => project (F z)) (volume.restrict unitCell) volume := by
    have hm : Measurable (fun z => project (F z)) := TorusArea.project_measurable.comp hF.measurable
    refine ⟨hm, Measure.ext fun T hT => ?_⟩
    have hT' : MeasurableSet (project ⁻¹' T) := TorusArea.project_measurable hT
    rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT)]
    have := cell_invariant hF hequiv hT' (fun p k => by
      change project (p + lattice k) ∈ T ↔ project p ∈ T
      rw [Periodization.project_lattice])
    rw [show (fun z => project (F z)) ⁻¹' T = F ⁻¹' (project ⁻¹' T) from rfl, this]
    exact TorusArea.cell_volume hT
  calc ∫⁻ z in unitCell, φ (F z) = ∫⁻ z in unitCell, φ' (project (F z)) := by
        simp only [← hφeq]
    _ = ∫⁻ x, φ' x := hG.lintegral_comp hφ'm
    _ = ∫⁻ z in unitCell, φ' (project z) := (TorusArea.project_preserving.lintegral_comp hφ'm).symm
    _ = ∫⁻ z in unitCell, φ z := by simp only [← hφeq]

/-! ## The recentered time-one map -/

theorem contDiff_velocity (X : IncompressibleFlow) (t : ℝ) :
    ContDiff ℝ 1 (X.velocity t) := by
  have h : ContDiff ℝ ∞ (fun p : Plane => (Function.uncurry X.velocity) (t, p)) :=
    X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id)
  exact h.of_le (by exact_mod_cast le_top)

theorem continuous_velocity (X : IncompressibleFlow) :
    Continuous (Function.uncurry X.velocity) := X.smoothVelocity.continuous

theorem continuous_trajectory (X : IncompressibleFlow) :
    Continuous (Function.uncurry X.trajectory) := X.smoothTrajectory.continuous

/-- The spatial mean `v̄(t)` of the velocity at time `t`. -/
def meanVelocity (X : IncompressibleFlow) (t : ℝ) : Plane := ∫ y in unitCell, X.velocity t y

/-- The shift `a = ∫₀¹ v̄`. -/
def meanShift (X : IncompressibleFlow) : Plane := ∫ t in (0 : ℝ)..1, meanVelocity X t

/-- The time-one map of the flow, followed by the translation by `-a`. -/
def recentered (X : IncompressibleFlow) (z : Plane) : Plane := X.trajectory 1 z - meanShift X

theorem continuous_meanVelocity (X : IncompressibleFlow) : Continuous (meanVelocity X) := by
  have h : meanVelocity X = fun t => ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      X.velocity t (pt q.1 q.2) := funext fun t => integral_cell _
  rw [h]
  refine continuous_parametric_integral_of_continuous (μ := volume) (f := fun t q => X.velocity t (pt q.1 q.2))
    ?_ (isCompact_Icc.prod isCompact_Icc)
  exact (continuous_velocity X).comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd))

theorem continuous_recentered (X : IncompressibleFlow) : Continuous (recentered X) :=
  (((continuous_trajectory X).comp (continuous_const.prodMk continuous_id))).sub continuous_const

theorem recentered_equivariant (X : IncompressibleFlow) (p : Plane) (k : Fin 2 → ℤ) :
    recentered X (p + lattice k) = recentered X p + lattice k := by
  unfold recentered; rw [X.equivariant]; abel

theorem recentered_preserving (X : IncompressibleFlow) :
    MeasurePreserving (recentered X) volume volume := by
  have h1 := X.preservesArea 1 ⟨zero_le_one, le_rfl⟩
  have h2 : MeasurePreserving (fun w : Plane => w - meanShift X) volume volume :=
    measurePreserving_sub_right volume _
  exact h2.comp h1

/-- The displacement of a point under the recentered map. -/
theorem norm_recentered_sub_le (X : IncompressibleFlow) (z : Plane) :
    ‖recentered X z - z‖ ≤
      ∫ t in (0 : ℝ)..1, ‖X.velocity t (X.trajectory t z) - meanVelocity X t‖ := by
  have hγ : Continuous (fun t : ℝ => X.trajectory t z) :=
    (continuous_trajectory X).comp (continuous_id.prodMk continuous_const)
  have hb : Continuous (fun t : ℝ => X.velocity t (X.trajectory t z)) :=
    (continuous_velocity X).comp (continuous_id.prodMk hγ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => X.trajectory t z) (f' := fun t => X.velocity t (X.trajectory t z))
    (a := 0) (b := 1) (fun t ht => X.solves t (by simpa [uIcc_of_le zero_le_one] using ht) z)
    (hb.intervalIntegrable _ _)
  have heq : recentered X z - z =
      ∫ t in (0 : ℝ)..1, (X.velocity t (X.trajectory t z) - meanVelocity X t) := by
    have h0 : X.trajectory 0 z = z := by simp [X.initial]
    rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
      ((continuous_meanVelocity X).intervalIntegrable _ _), hFTC, h0]
    change X.trajectory 1 z - meanShift X - z = _
    unfold meanShift
    abel
  rw [heq]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

theorem unitCell_subset_closedBall : unitCell ⊆ Metric.closedBall (0 : Plane) 2 := by
  intro p hp
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 := hp 0
  have h1 := hp 1
  have e0 : ‖p 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h0.1, h0.2]
  have e1 : ‖p 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h1.1, h1.2]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

theorem integrableOn_cell {E : Type*} [NormedAddCommGroup E] {G : Plane → E} (hG : Continuous G) :
    IntegrableOn G unitCell :=
  (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) 2)).mono_set
    unitCell_subset_closedBall

/-- The distance from the velocity at `y` to its spatial mean. -/
def velDev (X : IncompressibleFlow) (t : ℝ) (y : Plane) : ℝ :=
  ‖X.velocity t y - meanVelocity X t‖

theorem continuous_velDev (X : IncompressibleFlow) :
    Continuous (fun q : ℝ × Plane => velDev X q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × Plane => X.velocity q.1 q.2) := continuous_velocity X
  have h2 : Continuous (fun q : ℝ × Plane => meanVelocity X q.1) :=
    (continuous_meanVelocity X).comp continuous_fst
  exact (h1.sub h2).norm

theorem velDev_nonneg (X : IncompressibleFlow) (t : ℝ) (y : Plane) : 0 ≤ velDev X t y :=
  norm_nonneg _

theorem continuous_velDev_traj (X : IncompressibleFlow) :
    Continuous (fun p : Plane × ℝ => velDev X p.2 (X.trajectory p.2 p.1)) := by
  have hs : Continuous (fun p : Plane × ℝ => ((p.2, p.1) : ℝ × Plane)) :=
    continuous_snd.prodMk continuous_fst
  have h1 : Continuous (fun p : Plane × ℝ => X.trajectory p.2 p.1) :=
    (continuous_trajectory X).comp hs
  have h2 : Continuous (fun p : Plane × ℝ => ((p.2, X.trajectory p.2 p.1) : ℝ × Plane)) :=
    continuous_snd.prodMk h1
  have h3 := (continuous_velDev X).comp h2
  simpa only [Function.comp_def] using h3

theorem ofReal_norm_recentered_sub_le (X : IncompressibleFlow) (z : Plane) :
    ENNReal.ofReal ‖recentered X z - z‖ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (velDev X t (X.trajectory t z)) := by
  have hc : Continuous (fun t : ℝ => velDev X t (X.trajectory t z)) := by
    have h := (continuous_velDev_traj X).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((z, t) : Plane × ℝ))
    simpa only [Function.comp_def] using h
  have hI : ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, velDev X t (X.trajectory t z)) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (velDev X t (X.trajectory t z)) :=
    ofReal_integral_eq_lintegral_ofReal
      ((hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun t => velDev_nonneg X t _)
  rw [← hI, ← intervalIntegral.integral_of_le zero_le_one]
  exact ENNReal.ofReal_le_ofReal (norm_recentered_sub_le X z)

theorem lintegral_velDev_traj_le (X : IncompressibleFlow) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ z in unitCell, ENNReal.ofReal (velDev X t (X.trajectory t z)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Concatenation.density X t) := by
  have hcont : Continuous (velDev X t) := by
    have h := (continuous_velDev X).comp
      (continuous_const.prodMk continuous_id : Continuous fun y : Plane => ((t, y) : ℝ × Plane))
    simpa only [Function.comp_def] using h
  have hper : ∀ p k, ENNReal.ofReal (velDev X t (p + lattice k)) =
      ENNReal.ofReal (velDev X t p) := by
    intro p k; simp only [velDev, X.periodic]
  rw [lintegral_cell_comp (F := X.trajectory t) (X.preservesArea t (Ioc_subset_Icc_self ht))
    (X.equivariant t) (φ := fun y => ENNReal.ofReal (velDev X t y))
    hcont.measurable.ennreal_ofReal hper]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hcont)
    (Filter.Eventually.of_forall fun y => velDev_nonneg X t y)]
  exact ENNReal.ofReal_le_ofReal
    (torus_poincare (contDiff_velocity X t) (fun p k => X.periodic t p k))

/-- The `L¹` displacement of the recentered map is at most `√2` times the cost. -/
theorem integral_recentered_sub_le (X : IncompressibleFlow) :
    ∫ z in unitCell, ‖recentered X z - z‖ ≤ Real.sqrt 2 * cost X := by
  have hdens := Concatenation.density_continuous X
  have hmeas : Measurable (fun p : Plane × ℝ => ENNReal.ofReal (velDev X p.2 (X.trajectory p.2 p.1))) :=
    (continuous_velDev_traj X).measurable.ennreal_ofReal
  have hcont : Continuous (fun z => ‖recentered X z - z‖) :=
    ((continuous_recentered X).sub continuous_id).norm
  have hsw : ∫⁻ z in unitCell, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (velDev X t (X.trajectory t z)) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in unitCell, ENNReal.ofReal (velDev X t (X.trajectory t z)) :=
    lintegral_lintegral_swap
      (f := fun z t => ENNReal.ofReal (velDev X t (X.trajectory t z))) hmeas.aemeasurable
  have hdint : IntegrableOn (fun t => Real.sqrt 2 * Concatenation.density X t) (Ioc (0 : ℝ) 1) :=
    ((continuous_const.mul hdens).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hI : ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, Real.sqrt 2 * Concatenation.density X t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt 2 * Concatenation.density X t) :=
    ofReal_integral_eq_lintegral_ofReal hdint (Filter.Eventually.of_forall fun t =>
      mul_nonneg (Real.sqrt_nonneg 2) (integral_nonneg fun _ => gradientSize_nonneg _))
  have hcost : ∫ t in Ioc (0 : ℝ) 1, Real.sqrt 2 * Concatenation.density X t =
      Real.sqrt 2 * cost X := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]; rfl
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg 2) (cost_nonneg X))).1 ?_
  have hL : ENNReal.ofReal (∫ z in unitCell, ‖recentered X z - z‖) =
      ∫⁻ z in unitCell, ENNReal.ofReal ‖recentered X z - z‖ :=
    ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hcont)
      (Filter.Eventually.of_forall fun z => norm_nonneg _)
  rw [← hcost, hI, hL]
  calc ∫⁻ z in unitCell, ENNReal.ofReal ‖recentered X z - z‖
      ≤ ∫⁻ z in unitCell, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (velDev X t (X.trajectory t z)) :=
        lintegral_mono fun z => ofReal_norm_recentered_sub_le X z
    _ = _ := hsw
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht => lintegral_velDev_traj_le X ht

/-! ## Disks packed in the half-band (Step 3 of the proof, area of the half-band that is lost) -/

/-- Center of the `(i,k)` disk of the packing. -/
def packCenter (ε : ℝ) (i k : ℕ) : Plane :=
  WithLp.toLp 2 ![(2 * (i : ℝ) + 1) * ε, (2 * (k : ℝ) + 1) * ε]

lemma packCenter_zero (ε : ℝ) (i k : ℕ) : packCenter ε i k 0 = (2 * (i : ℝ) + 1) * ε := by
  simp [packCenter]

lemma packCenter_one (ε : ℝ) (i k : ℕ) : packCenter ε i k 1 = (2 * (k : ℝ) + 1) * ε := by
  simp [packCenter]

lemma coord_lt_of_mem_ball {c x : Plane} {ε : ℝ} (h : x ∈ Metric.ball c ε) (j : Fin 2) :
    |x j - c j| < ε := by
  have h1 : ‖x - c‖ < ε := by simpa [dist_eq_norm] using h
  have h2 := PiLp.norm_apply_le (x - c) j
  rw [Real.norm_eq_abs] at h2
  simp only [PiLp.sub_apply] at h2
  exact lt_of_le_of_lt h2 h1

lemma packCenter_disjoint {ε : ℝ} (hε : 0 < ε) {i k j l : ℕ} (h : (i, k) ≠ (j, l)) :
    Disjoint (Metric.ball (packCenter ε i k) ε) (Metric.ball (packCenter ε j l) ε) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have a0 := coord_lt_of_mem_ball hx 0
  have a1 := coord_lt_of_mem_ball hx 1
  have b0 := coord_lt_of_mem_ball hy 0
  have b1 := coord_lt_of_mem_ball hy 1
  rw [packCenter_zero] at a0 b0
  rw [packCenter_one] at a1 b1
  rw [abs_lt] at a0 a1 b0 b1
  by_cases hij : i = j
  · have hkl : k ≠ l := fun hkl => h (by rw [hij, hkl])
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
      nlinarith [a1.1, a1.2, b1.1, b1.2]
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      nlinarith [a1.1, a1.2, b1.1, b1.2]
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith [a0.1, a0.2, b0.1, b0.2]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith [a0.1, a0.2, b0.1, b0.2]

lemma packBall_subset {ε : ℝ} (hε : 0 < ε) {i k : ℕ} (hi : i < ⌊1 / (2 * ε)⌋₊)
    (hk : k < ⌊1 / (4 * ε)⌋₊) :
    Metric.ball (packCenter ε i k) ε ⊆ halfBand ∩ unitCell := by
  intro x hx
  have a0 := coord_lt_of_mem_ball hx 0
  have a1 := coord_lt_of_mem_ball hx 1
  rw [packCenter_zero, abs_lt] at a0
  rw [packCenter_one, abs_lt] at a1
  have hi' : (i : ℝ) + 1 ≤ ⌊1 / (2 * ε)⌋₊ := by exact_mod_cast hi
  have hk' : (k : ℝ) + 1 ≤ ⌊1 / (4 * ε)⌋₊ := by exact_mod_cast hk
  have f1 : (⌊1 / (2 * ε)⌋₊ : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have f2 : (⌊1 / (4 * ε)⌋₊ : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
  have g1 : (⌊1 / (2 * ε)⌋₊ : ℝ) * (2 * ε) ≤ 1 := by
    calc _ ≤ 1 / (2 * ε) * (2 * ε) := by gcongr
      _ = 1 := by field_simp
  have g2 : (⌊1 / (4 * ε)⌋₊ : ℝ) * (4 * ε) ≤ 1 := by
    calc _ ≤ 1 / (4 * ε) * (4 * ε) := by gcongr
      _ = 1 := by field_simp
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have x1pos : 0 < x 1 := by nlinarith
  have x1lt : x 1 < 1 / 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · show Int.fract (x 1) ∈ Ioo 0 (1 / 2 : ℝ)
    have : Int.fract (x 1) = x 1 := by
      rw [Int.fract_eq_self]; constructor <;> linarith
    rw [this]; exact ⟨x1pos, x1lt⟩
  · intro j
    fin_cases j
    · show x 0 ∈ Ico (0 : ℝ) 1
      constructor <;> nlinarith
    · show x 1 ∈ Ico (0 : ℝ) 1
      constructor <;> linarith

lemma pack_card_ge {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 16) :
    (1 : ℝ) / 32 ≤ (⌊1 / (2 * ε)⌋₊ : ℝ) * ⌊1 / (4 * ε)⌋₊ * ε ^ 2 := by
  have f1 := Nat.lt_floor_add_one (1 / (2 * ε))
  have f2 := Nat.lt_floor_add_one (1 / (4 * ε))
  set a : ℝ := (⌊1 / (2 * ε)⌋₊ : ℝ) with ha
  set b : ℝ := (⌊1 / (4 * ε)⌋₊ : ℝ) with hb
  have u1 : a * (2 * ε) ≥ 1 - 2 * ε := by
    have : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp
    nlinarith
  have u2 : b * (4 * ε) ≥ 1 - 4 * ε := by
    have : 1 / (4 * ε) * (4 * ε) = 1 := by field_simp
    nlinarith
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have p1 : a * ε ≥ 7 / 16 := by nlinarith
  have p2 : b * ε ≥ 3 / 16 := by nlinarith
  nlinarith [mul_le_mul p1 p2 (by norm_num) (by nlinarith)]

theorem area_halfBand_diff_ge {G : Set Plane} (hGm : MeasurableSet G) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1/16) (hG : mixed G (1/4) ε) :
    ENNReal.ofReal (Real.pi / 128) ≤ volume ((halfBand \ G) ∩ unitCell) := by
  set n₁ := ⌊1 / (2 * ε)⌋₊ with hn₁
  set n₂ := ⌊1 / (4 * ε)⌋₊ with hn₂
  set s : Finset (ℕ × ℕ) := Finset.range n₁ ×ˢ Finset.range n₂ with hs
  have hsub : (⋃ p ∈ s, (Metric.ball (packCenter ε p.1 p.2) ε \ G)) ⊆
      (halfBand \ G) ∩ unitCell := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨⟨i, k⟩, hik, hx⟩ := hx
    simp only [hs, Finset.mem_product, Finset.mem_range] at hik
    have := packBall_subset hε hik.1 hik.2 hx.1
    exact ⟨⟨this.1, hx.2⟩, this.2⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset]
  · have each : ∀ p ∈ s, ENNReal.ofReal (Real.pi * ε ^ 2 / 4) ≤
        volume (Metric.ball (packCenter ε p.1 p.2) ε \ G) := by
      intro p _
      have h := (hG (packCenter ε p.1 p.2)).2
      rw [Bressan.Chord.plane_ball_area _ hε.le] at h
      rw [← ofReal_measureReal (measure_ne_top_of_subset sdiff_subset
        (measure_ball_lt_top (x := packCenter ε p.1 p.2) (r := ε)).ne)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have := Finset.card_nsmul_le_sum s _ _ each
    refine le_trans ?_ this
    rw [nsmul_eq_mul, hs, Finset.card_product, Finset.card_range, Finset.card_range]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := pack_card_ge hε hε'
    push_cast
    have hp := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  · intro p _ q _ hpq
    have := packCenter_disjoint hε (i := p.1) (k := p.2) (j := q.1) (l := q.2) hpq
    exact this.mono sdiff_subset sdiff_subset
  · intro p _
    exact (measurableSet_ball).diff hGm

/-! ## The time-one map is injective, and mixing is invariant under translation -/

theorem recentered_injective (X : IncompressibleFlow) : Function.Injective (recentered X) := by
  obtain ⟨K, hK⟩ := (Separation.boundedLipschitz_of_periodic X.smoothVelocity X.periodic).lipschitz
  have h1 : Function.Injective (X.trajectory 1) :=
    PlaneODE.flow_injective (f := X.velocity) (Ψ := X.trajectory) hK
      (fun p => by simp [X.initial]) (fun p t ht => (X.solves t ht p).hasDerivWithinAt)
      ⟨zero_le_one, le_rfl⟩
  intro a b hab
  exact h1 (sub_left_injective hab)

theorem mixed_preimage_add {S : Set Plane} {κ ε : ℝ} (h : mixed S κ ε) (c : Plane) :
    mixed ((fun w => w + c) ⁻¹' S) κ ε := by
  intro p
  have hball : Metric.ball p ε = (fun w => w + c) ⁻¹' Metric.ball (p + c) ε := by
    ext w; simp [Metric.mem_ball]
  have hvol : ∀ U : Set Plane, volume.real ((fun w => w + c) ⁻¹' U) = volume.real U := by
    intro U; simp [Measure.real, measure_preimage_add_right]
  obtain ⟨h1, h2⟩ := h (p + c)
  simp only at h1 h2 ⊢
  constructor
  · rw [hball, ← Set.preimage_inter, hvol, hvol]; exact h1
  · rw [hball, ← Set.preimage_sdiff, hvol, hvol]; exact h2

/-! ## Areas in the unit cell -/

theorem measurableSet_halfBand : MeasurableSet halfBand := by
  have : Measurable (fun p : Plane => Int.fract (p 1)) :=
    measurable_fract.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact this (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) (1 / 2)))

theorem halfBand_periodic (p : Plane) (k : Fin 2 → ℤ) :
    p + lattice k ∈ halfBand ↔ p ∈ halfBand := by
  show Int.fract ((p + lattice k) 1) ∈ Ioo (0 : ℝ) (1 / 2) ↔ Int.fract (p 1) ∈ Ioo (0 : ℝ) (1 / 2)
  simp [lattice, Int.fract_add_intCast]

theorem volume_unitCell_ne_top : volume unitCell ≠ ⊤ :=
  ((measure_mono unitCell_subset_closedBall).trans_lt measure_closedBall_lt_top).ne

/-- The cell area of `A \ B` is the cell area of `A` minus that of `A ∩ B`. -/
theorem volume_diff_inter_cell {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume ((A \ B) ∩ unitCell) = volume (A ∩ unitCell) - volume ((A ∩ B) ∩ unitCell) := by
  have h : (A \ B) ∩ unitCell = (A ∩ unitCell) \ ((A ∩ B) ∩ unitCell) := by
    ext z; simp only [mem_inter_iff, mem_sdiff]; tauto
  have hsub : (A ∩ B) ∩ unitCell ⊆ A ∩ unitCell := fun z hz => ⟨hz.1.1, hz.2⟩
  rw [h, measure_sdiff hsub
    ((hA.inter hB).inter TorusArea.unitCell_measurable).nullMeasurableSet
    (measure_ne_top_of_subset (fun z hz => hz.2) volume_unitCell_ne_top)]

/-- The cell areas of `A \ F(A)` and of `{z ∈ A | F z ∉ A}` agree, for an injective, equivariant,
measure preserving `F`. -/
theorem volume_diff_image_eq {F : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (hequiv : ∀ p k, F (p + lattice k) = F p + lattice k) (hinj : Function.Injective F)
    {A : Set Plane} (hA : MeasurableSet A) (hAper : ∀ p k, p + lattice k ∈ A ↔ p ∈ A)
    (hGm : MeasurableSet (F '' A)) (hGper : ∀ p k, p + lattice k ∈ F '' A ↔ p ∈ F '' A) :
    volume ((A \ F '' A) ∩ unitCell) = volume ((A \ F ⁻¹' A) ∩ unitCell) := by
  rw [volume_diff_inter_cell hA hGm, volume_diff_inter_cell hA (hF.measurable hA)]
  congr 1
  have hP := Bressan.Speed.Rescale.cell_invariant hF hequiv (hGm.inter hA) (fun p k => by
    rw [mem_inter_iff, mem_inter_iff, hGper, hAper])
  have e : F ⁻¹' (F '' A ∩ A) = A ∩ F ⁻¹' A := by
    rw [preimage_inter, preimage_image_eq _ hinj]
  rw [e] at hP
  have e2 : (A ∩ F '' A) ∩ unitCell = (F '' A ∩ A) ∩ unitCell := by rw [inter_comm A]
  rw [e2]
  exact hP.symm

/-- The part of the unit cell within `δ` (vertically) of the boundary of the half-band. -/
def strip (δ : ℝ) : Set Plane :=
  {p | p ∈ unitCell ∧ (p 1 ∈ Ioo 0 δ ∨ p 1 ∈ Ioo (1 / 2 - δ) (1 / 2))}

theorem volume_strip_le {δ : ℝ} (hδ : 0 ≤ δ) : volume (strip δ) ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : strip δ ⊆
      Shear.coords ⁻¹' (Ico (0 : ℝ) 1 ×ˢ (Ioo 0 δ ∪ Ioo (1 / 2 - δ) (1 / 2))) := by
    intro p hp
    exact ⟨hp.1 0, hp.2⟩
  refine (measure_mono hsub).trans ?_
  rw [Shear.coords_preserves.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  calc volume (Ico (0 : ℝ) 1) * volume (Ioo 0 δ ∪ Ioo (1 / 2 - δ) (1 / 2))
      ≤ 1 * (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
        gcongr
        · simp
        · refine (measure_union_le _ _).trans ?_
          simp only [Real.volume_Ioo]
          apply le_of_eq
          congr 2 <;> ring_nf
    _ = ENNReal.ofReal (2 * δ) := by
        rw [one_mul, ← ENNReal.ofReal_add hδ hδ]; ring_nf

/-- A point of the half-band that the map `F` takes out of the half-band is either close to the
boundary of the half-band or moved by at least `δ`. -/
theorem mem_strip_or_far {F : Plane → Plane} {δ : ℝ} (hδ' : δ ≤ 1 / 4) {z : Plane}
    (hz : z ∈ (halfBand \ F ⁻¹' halfBand) ∩ unitCell) : z ∈ strip δ ∨ δ ≤ ‖F z - z‖ := by
  obtain ⟨⟨hzA, hzF⟩, hzc⟩ := hz
  by_contra hcon
  push Not at hcon
  obtain ⟨hns, hnear⟩ := hcon
  have hz1 : z 1 ∈ Ico (0 : ℝ) 1 := hzc 1
  have hfr : Int.fract (z 1) = z 1 := Int.fract_eq_self.2 hz1
  have hzA' : z 1 ∈ Ioo (0 : ℝ) (1 / 2) := by
    have : Int.fract (z 1) ∈ Ioo (0 : ℝ) (1 / 2) := hzA
    rwa [hfr] at this
  have hcoord : |F z 1 - z 1| < δ := by
    have h1 := PiLp.norm_apply_le (F z - z) 1
    rw [Real.norm_eq_abs] at h1
    simp only [PiLp.sub_apply] at h1
    exact lt_of_le_of_lt h1 hnear
  rw [abs_lt] at hcoord
  have hnot : ¬ (0 < F z 1 ∧ F z 1 < 1 / 2) := by
    rintro ⟨h0, h1⟩
    apply hzF
    show Int.fract (F z 1) ∈ Ioo (0 : ℝ) (1 / 2)
    rw [Int.fract_eq_self.2 ⟨h0.le, by linarith⟩]
    exact ⟨h0, h1⟩
  apply hns
  refine ⟨hzc, ?_⟩
  by_cases hv : F z 1 ≤ 0
  · left; exact ⟨hzA'.1, by linarith⟩
  · right
    have : 1 / 2 ≤ F z 1 := by
      by_contra h
      exact hnot ⟨not_le.1 hv, not_le.1 h⟩
    exact ⟨by linarith, hzA'.2⟩

/-- Markov's inequality for the displacement. -/
theorem mul_volume_far_le {F : Plane → Plane} (hF : Continuous F) {δ : ℝ} :
    ENNReal.ofReal δ * volume ({z | δ ≤ ‖F z - z‖} ∩ unitCell) ≤
      ∫⁻ z in unitCell, ENNReal.ofReal ‖F z - z‖ := by
  have hcont : Continuous (fun z => ‖F z - z‖) := (hF.sub continuous_id).norm
  have hm : Measurable (fun z => ENNReal.ofReal ‖F z - z‖) := hcont.measurable.ennreal_ofReal
  have := mul_meas_ge_le_lintegral (μ := volume.restrict unitCell) hm (ENNReal.ofReal δ)
  have hset : {z | ENNReal.ofReal δ ≤ ENNReal.ofReal ‖F z - z‖} = {z | δ ≤ ‖F z - z‖} := by
    ext z
    exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
  rw [hset, Measure.restrict_apply (measurableSet_le measurable_const hcont.measurable)] at this
  exact this

theorem lattice_neg (k : Fin 2 → ℤ) : lattice (-k) = -lattice k := by
  ext i; simp [lattice]

/-- Step 3 of the proof of Theorem 1: mixing at a scale `ε < 1/16` costs at least `5·10⁻⁵`. -/
theorem uniform_cost : UniformCost := by
  intro ε hε hε' X hmix
  have hFc : Continuous (recentered X) := continuous_recentered X
  have hinj := recentered_injective X
  have hGeq : recentered X '' halfBand = (fun w => w + meanShift X) ⁻¹' finalColor X := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by simp [recentered]⟩
    · rintro ⟨z, hz, hzw⟩
      have hzw' : X.trajectory 1 z = w + meanShift X := hzw
      exact ⟨z, hz, by unfold recentered; rw [hzw']; abel⟩
  have hGmix : mixed (recentered X '' halfBand) (1 / 4) ε := by
    rw [hGeq]; exact mixed_preimage_add hmix _
  have hGm : MeasurableSet (recentered X '' halfBand) :=
    measurableSet_halfBand.image_of_continuousOn_injOn hFc.continuousOn hinj.injOn
  have hGper : ∀ p k, p + lattice k ∈ recentered X '' halfBand ↔ p ∈ recentered X '' halfBand := by
    intro p k
    constructor
    · rintro ⟨z, hz, hzp⟩
      refine ⟨z + lattice (-k), (halfBand_periodic z (-k)).2 hz, ?_⟩
      rw [recentered_equivariant, hzp, lattice_neg]; abel
    · rintro ⟨z, hz, hzp⟩
      exact ⟨z + lattice k, (halfBand_periodic z k).2 hz, by rw [recentered_equivariant, hzp]⟩
  have h1 := area_halfBand_diff_ge hGm hε hε' hGmix
  have h2 := volume_diff_image_eq (recentered_preserving X) (recentered_equivariant X) hinj
    measurableSet_halfBand halfBand_periodic hGm hGper
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  set δ : ℝ := Real.pi / 512 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by rw [hδdef]; linarith
  set B := volume ({z | δ ≤ ‖recentered X z - z‖} ∩ unitCell) with hBdef
  have h3 : volume ((halfBand \ recentered X ⁻¹' halfBand) ∩ unitCell) ≤ volume (strip δ) + B := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    rcases mem_strip_or_far hδ' hz with h | h
    · left; exact h
    · right; exact ⟨h, hz.2⟩
  have h4 := volume_strip_le hδ.le
  have h5 := mul_volume_far_le hFc (δ := δ)
  have hcont : Continuous (fun z => ‖recentered X z - z‖) :=
    ((continuous_recentered X).sub continuous_id).norm
  have h6 : ∫⁻ z in unitCell, ENNReal.ofReal ‖recentered X z - z‖ ≤
      ENNReal.ofReal (Real.sqrt 2 * cost X) := by
    have hL : ENNReal.ofReal (∫ z in unitCell, ‖recentered X z - z‖) =
        ∫⁻ z in unitCell, ENNReal.ofReal ‖recentered X z - z‖ :=
      ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hcont)
        (Filter.Eventually.of_forall fun z => norm_nonneg _)
    rw [← hL]
    exact ENNReal.ofReal_le_ofReal (integral_recentered_sub_le X)
  have hBfin : B ≠ ⊤ := measure_ne_top_of_subset inter_subset_right volume_unitCell_ne_top
  have hkey : ENNReal.ofReal (Real.pi / 128) ≤ ENNReal.ofReal (Real.pi / 256) + B := by
    calc ENNReal.ofReal (Real.pi / 128) ≤ volume ((halfBand \ recentered X '' halfBand) ∩ unitCell) := h1
      _ = volume ((halfBand \ recentered X ⁻¹' halfBand) ∩ unitCell) := h2
      _ ≤ volume (strip δ) + B := h3
      _ ≤ ENNReal.ofReal (2 * δ) + B := by gcongr
      _ = ENNReal.ofReal (Real.pi / 256) + B := by rw [hδdef]; ring_nf
  have hr1 : Real.pi / 128 ≤ Real.pi / 256 + B.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hBfin⟩) hkey
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add ENNReal.ofReal_ne_top hBfin,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hr2 : δ * B.toReal ≤ Real.sqrt 2 * cost X := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h5.trans h6)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg 2) (cost_nonneg X))] at this
  have hsq : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  by_contra hlt
  push Not at hlt
  have hc0 := cost_nonneg X
  have hsqnn := Real.sqrt_nonneg 2
  have hBlow : Real.pi / 256 ≤ B.toReal := by linarith
  have h7 : δ * (Real.pi / 256) ≤ δ * B.toReal := mul_le_mul_of_nonneg_left hBlow hδ.le
  have h8 : Real.sqrt 2 * cost X ≤ 1.4143 * (5e-5) := by
    calc Real.sqrt 2 * cost X ≤ 1.4143 * cost X := by gcongr
      _ ≤ 1.4143 * 5e-5 := by gcongr
  rw [hδdef] at h7
  nlinarith [h7, hr2, h8, hπ]

end Bressan.DoubleLog
