import Superexponential.Ambrosio.MollifyDiv
import Superexponential.ChordCells

/-!
# Mollification does not increase the cost

For `w = u * ρ_δ` and `ε > 0`, the matrix field `ψ = -Dw / sqrt (|Dw|² + ε²)` is smooth, periodic, and
has Frobenius norm below one. Integration by parts on the torus and Fubini give
`∫_{cell} |Dw|²/sqrt(|Dw|²+ε²) = ∫_{cell} w · div ψ = ∫ ρ_δ(y) ∫_{cell} u · div ψ(· + y) dy ≤ |Du|(𝕋²)`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential.Ambrosio.Mollify

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

lemma gradientSize_eq (L : Plane →L[ℝ] Plane) :
    gradientSize L = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (L (EuclideanSpace.single j 1) i) ^ 2) := by
  unfold gradientSize
  simp_rw [norm_sq_plane]
  rw [Finset.sum_comm]

lemma volume_unitCell : volume unitCell = 1 := by
  have := volume_lift_inter_cellAt (T := (univ : Set TwoTorus)) MeasurableSet.univ 0
  have e : cellAt 0 = unitCell := by ext x; simp [cellAt]
  rw [e, preimage_univ, univ_inter] at this
  rw [this, Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [AddCircle.measure_univ]

lemma fderiv_coord_apply {w : Plane → Plane} (hw : ContDiff ℝ ∞ w) (i j : Fin 2) (p : Plane) :
    fderiv ℝ (fun p => w p i) p (EuclideanSpace.single j 1) =
      fderiv ℝ w p (EuclideanSpace.single j 1) i := by
  have := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp p
    (hw.differentiable (by simp) |>.differentiableAt.hasFDerivAt)
  have e : fderiv ℝ (fun p => w p i) p =
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ w p) := this.fderiv
  rw [e]; rfl

/-! ## The matrix field -/

/-- The entry `∂ⱼ wᵢ`. -/
def ent (w : Plane → Plane) (i j : Fin 2) (p : Plane) : ℝ :=
  fderiv ℝ w p (EuclideanSpace.single j 1) i

/-- `|Dw|²`. -/
def qq (w : Plane → Plane) (p : Plane) : ℝ := ∑ i, ∑ j, (ent w i j p) ^ 2

/-- `sqrt (|Dw|² + ε²)`. -/
def SS (w : Plane → Plane) (ε : ℝ) (p : Plane) : ℝ := Real.sqrt (qq w p + ε ^ 2)

/-- The entries of `ψ = -Dw / sqrt (|Dw|² + ε²)`. -/
def ff (w : Plane → Plane) (ε : ℝ) (i j : Fin 2) (p : Plane) : ℝ := -ent w i j p / SS w ε p

/-- The rows of `ψ`. -/
def psi (w : Plane → Plane) (ε : ℝ) (i : Fin 2) (p : Plane) : Plane :=
  ∑ j, ff w ε i j p • EuclideanSpace.single j (1 : ℝ)

lemma ent_contDiff {w : Plane → Plane} (hw : IsPeriodicTest w) (i j : Fin 2) :
    ContDiff ℝ ∞ (ent w i j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ w) := hw.1.fderiv_right (by simp)
  exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp (hd.clm_apply contDiff_const)

lemma ent_periodic {w : Plane → Plane} (hw : IsPeriodicTest w) (i j : Fin 2) (p : Plane)
    (k : Fin 2 → ℤ) : ent w i j (p + lattice k) = ent w i j p := by
  simp only [ent, fderiv_periodic hw.2]

lemma qq_contDiff {w : Plane → Plane} (hw : IsPeriodicTest w) : ContDiff ℝ ∞ (qq w) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => (ent_contDiff hw i j).pow 2

lemma qq_nonneg (w : Plane → Plane) (p : Plane) : 0 ≤ qq w p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma SS_pos (w : Plane → Plane) {ε : ℝ} (hε : 0 < ε) (p : Plane) : 0 < SS w ε p :=
  Real.sqrt_pos.2 (by have := qq_nonneg w p; positivity)

lemma SS_contDiff {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (SS w ε) :=
  ((qq_contDiff hw).add contDiff_const).sqrt fun p => by
    have := qq_nonneg w p; positivity

lemma ff_contDiff {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) :
    ContDiff ℝ ∞ (ff w ε i j) :=
  ((ent_contDiff hw i j).neg).div (SS_contDiff hw hε) fun p => (SS_pos w hε p).ne'

lemma ff_periodic {w : Plane → Plane} (hw : IsPeriodicTest w) (ε : ℝ) (i j : Fin 2) (p : Plane)
    (k : Fin 2 → ℤ) : ff w ε i j (p + lattice k) = ff w ε i j p := by
  have h1 : qq w (p + lattice k) = qq w p := by simp only [qq, ent_periodic hw]
  simp only [ff, SS, ent_periodic hw, h1]

lemma psi_apply (w : Plane → Plane) (ε : ℝ) (i j : Fin 2) (p : Plane) :
    psi w ε i p j = ff w ε i j p := by
  simp only [psi, WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases j <;> simp

lemma psi_test {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε) (i : Fin 2) :
    IsPeriodicTest (psi w ε i) := by
  refine ⟨ContDiff.sum fun j _ => (ff_contDiff hw hε i j).smul contDiff_const, fun p k => ?_⟩
  ext l
  rw [psi_apply, psi_apply, ff_periodic hw]

lemma psi_norm (w : Plane → Plane) {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    ∑ i, ‖psi w ε i p‖ ^ 2 ≤ 1 := by
  have h1 : ∑ i, ‖psi w ε i p‖ ^ 2 = qq w p / (qq w p + ε ^ 2) := by
    simp_rw [norm_sq_plane, psi_apply, ff, div_pow, neg_sq, SS,
      Real.sq_sqrt (add_nonneg (qq_nonneg w p) (sq_nonneg ε))]
    simp only [qq, ← Finset.sum_div]
  rw [h1, div_le_one (by have := qq_nonneg w p; positivity)]
  nlinarith [sq_nonneg ε]


lemma ff_deriv_continuous {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε)
    (i j l : Fin 2) : Continuous fun p => fderiv ℝ (ff w ε i j) p (EuclideanSpace.single l 1) :=
  have hd : ContDiff ℝ ∞ (fderiv ℝ (ff w ε i j)) := (ff_contDiff hw hε i j).fderiv_right (by simp)
  (hd.clm_apply contDiff_const).continuous

lemma divergence_psi {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε) (i : Fin 2)
    (p : Plane) :
    divergence (psi w ε i) p = ∑ j, fderiv ℝ (ff w ε i j) p (EuclideanSpace.single j 1) := by
  rw [divergence_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (fun p => psi w ε i p l) = ff w ε i l := funext fun p => psi_apply w ε i l p
  rw [← fderiv_coord_apply (psi_test hw hε i).1 l l p, e]

/-- Integration by parts: `∫_{cell} |Dw|² / S = ∑ᵢ ∫_{cell} wᵢ div (ψᵢ)`. -/
lemma qq_div_eq {w : Plane → Plane} (hw : IsPeriodicTest w) {ε : ℝ} (hε : 0 < ε) :
    ∫ p in unitCell, qq w p / SS w ε p =
      ∑ i, ∫ p in unitCell, w p i * divergence (psi w ε i) p := by
  have hwi : ∀ i : Fin 2, IsPeriodicTest (fun p => w p i) := isPeriodicTest_coord hw
  have hwc : ∀ i : Fin 2, Continuous fun p => w p i :=
    fun i => (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp hw.1.continuous
  have hff : ∀ i j : Fin 2, IsPeriodicTest (ff w ε i j) :=
    fun i j => ⟨ff_contDiff hw hε i j, ff_periodic hw ε i j⟩
  -- the pointwise identity
  have e0 : ∀ p, qq w p / SS w ε p = ∑ i, ∑ j, ent w i j p ^ 2 / SS w ε p := fun p => by
    simp only [qq, Finset.sum_div]
  have e1 : ∀ i j, ∫ p in unitCell, ent w i j p ^ 2 / SS w ε p =
      ∫ p in unitCell, w p i * fderiv ℝ (ff w ε i j) p (EuclideanSpace.single j 1) := by
    intro i j
    have h := cell_ibp (hwi i) (hff i j) j
    simp_rw [fderiv_coord_apply hw.1] at h
    have e : ∀ p, fderiv ℝ w p (EuclideanSpace.single j 1) i * ff w ε i j p =
        -(ent w i j p ^ 2 / SS w ε p) := fun p => by
      simp only [ff, ent]; ring
    simp_rw [e] at h
    rw [integral_neg] at h
    linarith
  have hc1 : ∀ i j, Continuous fun p => ent w i j p ^ 2 / SS w ε p := fun i j =>
    ((ent_contDiff hw i j).continuous.pow 2).div (SS_contDiff hw hε).continuous
      fun p => (SS_pos w hε p).ne'
  have hc2 : ∀ i j, Continuous fun p =>
      w p i * fderiv ℝ (ff w ε i j) p (EuclideanSpace.single j 1) :=
    fun i j => (hwc i).mul (ff_deriv_continuous hw hε i j j)
  simp_rw [e0]
  rw [integral_finsetSum _ fun i _ => integrableOn_cell_of_continuous
    (continuous_finsetSum _ fun j _ => hc1 i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrableOn_cell_of_continuous (hc1 i j)]
  simp_rw [e1, divergence_psi hw hε, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrableOn_cell_of_continuous (hc2 i j)]

lemma ofReal_le_totalVariation (v : TwoTorus → Plane) (ψ : Fin 2 → Plane → Plane)
    (h1 : ∀ i, IsPeriodicTest (ψ i)) (h2 : ∀ p, ∑ i, ‖ψ i p‖ ^ 2 ≤ 1) :
    ENNReal.ofReal (∫ p in unitCell, ∑ i, v (project p) i * divergence (ψ i) p) ≤
      totalVariation v :=
  le_iSup_of_le ψ (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl))

lemma gradientSize_le {w : Plane → Plane} {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    gradientSize (fderiv ℝ w p) - ε ≤ qq w p / SS w ε p := by
  have hg : gradientSize (fderiv ℝ w p) = Real.sqrt (qq w p) := by
    rw [gradientSize_eq]; rfl
  set g := Real.sqrt (qq w p) with hgdef
  have hq := qq_nonneg w p
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hgsq : g ^ 2 = qq w p := Real.sq_sqrt hq
  have hS := SS_pos w hε p
  have hSsq : SS w ε p ^ 2 = qq w p + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : g ≤ SS w ε p := by nlinarith
  have h2 : SS w ε p ≤ g + ε := by nlinarith
  rw [hg, le_div_iff₀ hS, ← hgsq]
  nlinarith [mul_nonneg hg0 (sub_nonneg.2 h2), mul_nonneg hε.le (sub_nonneg.2 h1)]

theorem _root_.Superexponential.Ambrosio.mollifyCost : MollifyCost := by
  intro v hv hbd δ hδ
  obtain ⟨B, hB⟩ := hbd
  by_cases hTV : totalVariation v = ⊤
  · simp [hTV]
  set T := (totalVariation v).toReal with hT
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hm : Measurable (v ∘ project) := hv.comp project_measurable
  have hBu : ∀ p, ‖(v ∘ project) p‖ ≤ B := fun p => hB _
  have hper : IsPer (v ∘ project) := fun p k => by simp [Function.comp, project_add_lattice]
  obtain ⟨hsm, hpers⟩ := mollifySmooth v hv ⟨B, hB⟩ δ hδ
  set w := mollify δ (v ∘ project) with hwdef
  have hw : IsPeriodicTest w := ⟨hsm, hpers⟩
  have hcell : ∫ p in unitCell, gradientSize (fderiv ℝ w p) ≤ T := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- the integral of the right side
    have hint1 : IntegrableOn (fun p => gradientSize (fderiv ℝ w p)) unitCell := by
      refine integrableOn_cell_of_continuous ?_
      simp_rw [gradientSize_eq]
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((ent_contDiff hw i j).continuous.pow 2)).sqrt
    have hcq : Continuous fun p => qq w p / SS w ε p :=
      (qq_contDiff hw).continuous.div (SS_contDiff hw hε).continuous fun p => (SS_pos w hε p).ne'
    have hA : ∫ p in unitCell, (gradientSize (fderiv ℝ w p) - ε) ≤
        ∫ p in unitCell, qq w p / SS w ε p :=
      setIntegral_mono (hint1.sub (integrableOn_const volume_unitCell_ne_top))
        (integrableOn_cell_of_continuous hcq) fun p => gradientSize_le hε p
    rw [integral_sub hint1 (integrableOn_const volume_unitCell_ne_top)] at hA
    simp only [setIntegral_const, volume_unitCell, Measure.real, ENNReal.toReal_one, one_smul] at hA
    rw [qq_div_eq hw hε] at hA
    -- Fubini
    have hΨc : ∀ i : Fin 2, Continuous fun x => divergence (psi w ε i) x := fun i =>
      (isPeriodicTest_divergence (psi_test hw hε i)).1.continuous
    have hΨp : ∀ i : Fin 2, IsPer fun x => divergence (psi w ε i) x := fun i =>
      (isPeriodicTest_divergence (psi_test hw hε i)).2
    have e2 : ∀ i : Fin 2, ∫ x in unitCell, w x i * divergence (psi w ε i) x =
        ∫ y, rho δ y * ∫ x in unitCell, (v ∘ project) x i * divergence (psi w ε i) (x + y) :=
      fun i => mollify_pair_cell hm hBu hper (hΨc i) (hΨp i) δ i
    rw [Finset.sum_congr rfl fun i _ => e2 i,
      ← integral_finsetSum _ fun i _ =>
        mollify_pair_cell_integrable hm hBu hper (hΨc i) (hΨp i) δ i] at hA
    -- the inner integral is at most `T`
    have hJ : ∀ y, ∑ i : Fin 2, rho δ y * ∫ x in unitCell,
        (v ∘ project) x i * divergence (psi w ε i) (x + y) ≤ rho δ y * T := by
      intro y
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg δ y)
      rw [← integral_finsetSum]
      · have := ofReal_le_totalVariation v (fun i x => psi w ε i (x + y))
          (fun i => isPeriodicTest_add (psi_test hw hε i) y) (fun p => psi_norm w hε _)
        have e4 : ∀ (i : Fin 2) x, divergence (fun x => psi w ε i (x + y)) x =
            divergence (psi w ε i) (x + y) := fun i x => by
          simp only [divergence, fderiv_comp_add_right]
        simp only [e4] at this
        exact (ENNReal.ofReal_le_iff_le_toReal hTV).1 this
      · intro i _
        obtain ⟨C, hC⟩ := periodic_bounded (hΨp i) (hΨc i)
        refine integrableOn_cell_of_bounded (B := B * C) ?_ fun x => ?_
        · exact ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable.comp hm).mul
            ((hΨc i).comp (continuous_id.add continuous_const)).measurable
        · rw [norm_mul]
          have h1 : ‖(v ∘ project) x i‖ ≤ B := (PiLp.norm_apply_le _ i).trans (hBu x)
          exact mul_le_mul h1 (hC (x + y)) (norm_nonneg _) ((norm_nonneg _).trans h1)
    have hB2 : ∫ y, ∑ i : Fin 2, rho δ y * ∫ x in unitCell,
        (v ∘ project) x i * divergence (psi w ε i) (x + y) ≤ T := by
      calc _ ≤ ∫ y, rho δ y * T :=
            integral_mono (integrable_finsetSum _ fun i _ =>
              mollify_pair_cell_integrable hm hBu hper (hΨc i) (hΨp i) δ i)
              ((rho_integrable δ).mul_const T) hJ
        _ = T := by rw [integral_mul_const, rho_integral, one_mul]
    linarith
  calc ENNReal.ofReal (∫ p in unitCell, gradientSize (fderiv ℝ w p))
      ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal hcell
    _ = totalVariation v := ENNReal.ofReal_toReal hTV

end Superexponential.Ambrosio.Mollify
