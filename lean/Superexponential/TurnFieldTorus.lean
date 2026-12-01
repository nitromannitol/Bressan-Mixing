import Superexponential.AppendixFields
import Superexponential.TurnFieldCore
import Superexponential.TurnFieldTranslate
import Superexponential.Smoothing.FlowDivergence
import Superexponential.Smoothing.ShearFlow

/-!
# The turn field on the torus: measurability, the bound, and the passage to centered coordinates
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

open TurnSlices

/-- The point `(y₁, y₂)` of the plane. -/
def pl (y : ℝ × ℝ) : Plane := WithLp.toLp 2 ![y.1, y.2]

/-- The centered field: the turn field as a function of the centered coordinates `y`. -/
def uField (ℓ σ : ℝ) (y : ℝ × ℝ) : Plane :=
  if max |y.1| |y.2| < ℓ / 2 then
    if |y.2| < |y.1| then WithLp.toLp 2 ![0, σ * (2 * y.1)]
    else WithLp.toLp 2 ![σ * (-(2 * y.2)), 0]
  else 0

theorem measurable_centered (c : TwoTorus) : Measurable (centered c) := by
  have h : ∀ f : TwoTorus → UnitAddCircle, Measurable f →
      Measurable fun z => ((AddCircle.equivIco 1 (-(1 / 2 : ℝ)) (f z) : Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) : ℝ) :=
    fun f hf => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2 : ℝ))).measurable.comp hf)
  exact (h (fun z => z.1 - c.1) (measurable_fst.sub_const _)).prodMk
    (h (fun z => z.2 - c.2) (measurable_snd.sub_const _))

theorem measurable_toLp_pair {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => (WithLp.toLp 2 ![f y, g y] : Plane) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i => by fin_cases i <;> simpa)

theorem measurable_uField (ℓ σ : ℝ) : Measurable (uField ℓ σ) := by
  unfold uField
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ ?_) measurable_const
  · exact measurable_toLp_pair measurable_const (by fun_prop)
  · exact measurable_toLp_pair (by fun_prop) measurable_const

theorem norm_uField_le (ℓ σ : ℝ) (hℓ : 0 ≤ ℓ) (hσ : |σ| = 1) (y : ℝ × ℝ) :
    ‖uField ℓ σ y‖ ≤ ℓ := by
  unfold uField
  split_ifs with h1 h2
  · have : |y.1| < ℓ / 2 := lt_of_le_of_lt (le_max_left _ _) h1
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hσ]
    linarith
  · have : |y.2| < ℓ / 2 := lt_of_le_of_lt (le_max_right _ _) h1
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hσ]
    linarith
  · simpa using hℓ


theorem uField_zero (ℓ σ : ℝ) (y : ℝ × ℝ) :
    (uField ℓ σ y) 0 = σ * (TB (ℓ / 2)).indicator (fun y => -(2 * y.2)) y := by
  unfold uField
  by_cases h1 : max |y.1| |y.2| < ℓ / 2
  · by_cases h2 : |y.2| < |y.1|
    · have : y ∉ TB (ℓ / 2) := fun h => absurd h.1 (not_le.2 h2)
      simp [h1, h2, indicator_of_notMem this]
    · have : y ∈ TB (ℓ / 2) := ⟨not_lt.1 h2, (max_lt_iff.1 h1).2⟩
      simp [h1, h2, indicator_of_mem this]
  · have : y ∉ TB (ℓ / 2) := fun h => h1 (max_lt_iff.2 ⟨lt_of_le_of_lt h.1 h.2, h.2⟩)
    simp [h1, indicator_of_notMem this]

theorem uField_one (ℓ σ : ℝ) (y : ℝ × ℝ) :
    (uField ℓ σ y) 1 = σ * (LR (ℓ / 2)).indicator (fun y => 2 * y.1) y := by
  unfold uField
  by_cases h1 : max |y.1| |y.2| < ℓ / 2
  · by_cases h2 : |y.2| < |y.1|
    · have : y ∈ LR (ℓ / 2) := ⟨h2, (max_lt_iff.1 h1).1⟩
      simp [h1, h2, indicator_of_mem this]
    · have : y ∉ LR (ℓ / 2) := fun h => h2 h.1
      simp [h1, h2, indicator_of_notMem this]
  · have : y ∉ LR (ℓ / 2) := fun h => h1 (max_lt_iff.2 ⟨h.2, lt_trans h.1 h.2⟩)
    simp [h1, indicator_of_notMem this]

theorem uField_eq_zero {ℓ σ : ℝ} {y : ℝ × ℝ} (h : ¬ max |y.1| |y.2| < ℓ / 2) : uField ℓ σ y = 0 := by
  simp [uField, h]

theorem pl_apply_zero (y : ℝ × ℝ) : (pl y) 0 = y.1 := rfl
theorem pl_apply_one (y : ℝ × ℝ) : (pl y) 1 = y.2 := rfl

theorem pl_add (y z : ℝ × ℝ) : pl (y + z) = pl y + pl z := by
  ext i; fin_cases i <;> rfl

theorem project_add_lattice (p : Plane) (k : Fin 2 → ℤ) : project (p + lattice k) = project p := by
  simp [project, lattice]

theorem centered_pl (c y : ℝ × ℝ) (h1 : y.1 ∈ Ico (-(1 / 2 : ℝ)) (1 / 2))
    (h2 : y.2 ∈ Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    centered (((c.1 : ℝ) : UnitAddCircle), ((c.2 : ℝ) : UnitAddCircle)) (project (pl (c + y))) = y := by
  have e : ∀ a b : ℝ, ((a + b : ℝ) : UnitAddCircle) - (a : UnitAddCircle) = (b : UnitAddCircle) :=
    fun a b => by rw [AddCircle.coe_add]; abel
  have h1' : y.1 ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by norm_num; exact ⟨h1.1, h1.2⟩
  have h2' : y.2 ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by norm_num; exact ⟨h2.1, h2.2⟩
  simp only [centered, project, pl_apply_zero, pl_apply_one, Prod.fst_add, Prod.snd_add, e]
  rw [AddCircle.equivIco_coe_of_mem h1', AddCircle.equivIco_coe_of_mem h2']


theorem coords_eq (p : Plane) : Smoothing.Shear.coords p = (p 0, p 1) := rfl

theorem coords_symm_eq (y : ℝ × ℝ) : Smoothing.Shear.coords.symm y = pl y := by
  ext i; fin_cases i <;> rfl

/-- An integral over the unit cell, as an integral over `[0, 1)²`. -/
theorem integral_unitCell_pl (G : Plane → ℝ) :
    ∫ p in unitCell, G p = ∫ y in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, G (pl y) := by
  have cell : unitCell = Smoothing.Shear.coords ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    ext p
    change (∀ i : Fin 2, p i ∈ Ico (0 : ℝ) 1) ↔ p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h i => by fin_cases i <;> tauto⟩
  have transf := Smoothing.Shear.coords_preserves.setIntegral_preimage_emb
    Smoothing.Shear.coords.measurableEmbedding (fun q : ℝ × ℝ => G (pl q))
    (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
  rw [cell]
  rw [← transf]
  congr 1
  funext p
  rw [← coords_symm_eq]
  simp


open Smoothing.FlowDivergence in
theorem pl_eq (y : ℝ × ℝ) : pl y = y.1 • e₀ + y.2 • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁, pl]

theorem continuous_pl : Continuous pl := by
  have : pl = fun y => y.1 • Smoothing.FlowDivergence.e₀ + y.2 • Smoothing.FlowDivergence.e₁ :=
    funext pl_eq
  rw [this]; fun_prop

open Smoothing.FlowDivergence in
/-- A `C¹` function of the plane, in the coordinates centered at `c`. -/
theorem c1fun_of_contDiff {g : Plane → ℝ} (hg : ContDiff ℝ 1 g) (c : Plane) :
    C1Fun (fun y => g (c + pl y)) (fun y => fderiv ℝ g (c + pl y) e₀)
      (fun y => fderiv ℝ g (c + pl y) e₁) where
  cont := hg.continuous.comp (continuous_const.add continuous_pl)
  cont1 := ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_pl)).clm_apply
    continuous_const
  cont2 := ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_pl)).clm_apply
    continuous_const
  d1 := by
    intro x y
    have line : HasDerivAt (fun s : ℝ => c + pl (s, y)) e₀ x := by
      simp_rw [pl_eq]
      have := (((hasDerivAt_id x).smul_const e₀).add_const (y • e₁)).const_add c
      simpa using this
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x line
  d2 := by
    intro x y
    have line : HasDerivAt (fun t : ℝ => c + pl (x, t)) e₁ y := by
      simp_rw [pl_eq]
      have := (((hasDerivAt_id y).smul_const e₁).const_add (x • e₀)).const_add c
      simpa using this
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y line

theorem fderiv_periodic_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E} (hf : ∀ p k, f (p + lattice k) = f p) (p : Plane)
    (k : Fin 2 → ℤ) : fderiv ℝ f (p + lattice k) = fderiv ℝ f p := by
  have : (fun x => f (x + lattice k)) = f := funext fun x => hf x k
  rw [← fderiv_comp_add_right (lattice k) (f := f) (x := p), this]

theorem periodic_bound {h : Plane → ℝ} (hc : Continuous h) (hp : ∀ p k, h (p + lattice k) = h p) :
    ∃ B, ∀ p, |h p| ≤ B := by
  have hx : ∀ x y : ℝ, h (pl (x + 1, y)) = h (pl (x, y)) := fun x y => by
    have : pl (x + 1, y) = pl (x, y) + lattice ![1, 0] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hp]
  have hy : ∀ x y : ℝ, h (pl (x, y + 1)) = h (pl (x, y)) := fun x y => by
    have : pl (x, y + 1) = pl (x, y) + lattice ![0, 1] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hp]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (f := fun y => h (pl y)) ((hc.comp continuous_pl).continuousOn)
  refine ⟨C, fun p => ?_⟩
  obtain ⟨x', hx', e1⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun x => h (pl (x, p 1))) (fun x => hx x (p 1)) one_pos (p 0)
  obtain ⟨y', hy', e2⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun y => h (pl (x', y))) (fun y => hy x' y) one_pos (p 1)
  have hp' : p = pl (p 0, p 1) := by ext i; fin_cases i <;> rfl
  rw [hp', ← Real.norm_eq_abs]
  simp only at e1 e2
  rw [e1, e2]
  exact hC (x', y') ⟨⟨hx'.1, hx'.2.le⟩, ⟨hy'.1, hy'.2.le⟩⟩


theorem turnField_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) (z : TwoTorus) :
    turnField a₁ a₂ ℓ ccw z =
      uField ℓ (if ccw then 1 else -1) (centered (turnCenter a₁ a₂ ℓ) z) := rfl

theorem abs_sigma (ccw : Bool) : |(if ccw then (1 : ℝ) else -1)| = 1 := by
  cases ccw <;> simp

theorem measurable_project : Measurable project := by
  unfold project
  exact ((AddCircle.measurable_mk'.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)).prodMk
    ((AddCircle.measurable_mk'.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))

theorem measurable_turnField (a₁ a₂ ℓ : ℝ) (ccw : Bool) : Measurable (turnField a₁ a₂ ℓ ccw) :=
  (measurable_uField ℓ _).comp (measurable_centered _)

theorem LR_subset_J {ℓ : ℝ} (hℓ1 : ℓ ≤ 1) :
    LR (ℓ / 2) ⊆ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  intro y ⟨h1, h2⟩
  have h3 := lt_trans h1 h2
  rw [abs_lt] at h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem TB_subset_J {ℓ : ℝ} (hℓ1 : ℓ ≤ 1) :
    TB (ℓ / 2) ⊆ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  intro y ⟨h1, h2⟩
  have h3 := lt_of_le_of_lt h1 h2
  rw [abs_lt] at h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem integral_pairing (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {Θ0 Θ1 : Plane → ℝ} (c0 : Continuous Θ0) (c1 : Continuous Θ1)
    (p0 : ∀ p k, Θ0 (p + lattice k) = Θ0 p) (p1 : ∀ p k, Θ1 (p + lattice k) = Θ1 p) :
    ∫ p in unitCell, ((turnField a₁ a₂ ℓ ccw (project p)) 0 * Θ0 p +
        (turnField a₁ a₂ ℓ ccw (project p)) 1 * Θ1 p) =
      (if ccw then (1 : ℝ) else -1) *
        ∫ y, ((TB (ℓ / 2)).indicator
            (fun y => -(2 * y.2) * Θ0 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) y +
          (LR (ℓ / 2)).indicator
            (fun y => 2 * y.1 * Θ1 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) y) := by
  set σ : ℝ := if ccw then 1 else -1 with hσdef
  set F : Plane → ℝ := fun p => (turnField a₁ a₂ ℓ ccw (project p)) 0 * Θ0 p +
    (turnField a₁ a₂ ℓ ccw (project p)) 1 * Θ1 p with hF
  set c₀ : ℝ × ℝ := (a₁ + ℓ / 2, a₂ + ℓ / 2) with hc₀
  have hmT : Measurable fun p => turnField a₁ a₂ ℓ ccw (project p) :=
    (measurable_turnField a₁ a₂ ℓ ccw).comp measurable_project
  have hFm : Measurable F := by
    simp only [hF]
    exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hmT).mul c0.measurable).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hmT).mul c1.measurable)
  obtain ⟨B0, hB0⟩ := periodic_bound c0 p0
  obtain ⟨B1, hB1⟩ := periodic_bound c1 p1
  have hFb : ∀ p, |F p| ≤ ℓ * B0 + ℓ * B1 := by
    intro p
    have hn : ‖turnField a₁ a₂ ℓ ccw (project p)‖ ≤ ℓ :=
      norm_uField_le ℓ _ hℓ.le (abs_sigma ccw) _
    have u0 : |(turnField a₁ a₂ ℓ ccw (project p)) 0| ≤ ℓ :=
      (PiLp.norm_apply_le _ 0).trans hn
    have u1 : |(turnField a₁ a₂ ℓ ccw (project p)) 1| ≤ ℓ :=
      (PiLp.norm_apply_le _ 1).trans hn
    simp only [hF]
    calc _ ≤ |(turnField a₁ a₂ ℓ ccw (project p)) 0 * Θ0 p| +
          |(turnField a₁ a₂ ℓ ccw (project p)) 1 * Θ1 p| := abs_add_le _ _
      _ ≤ ℓ * B0 + ℓ * B1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul u0 (hB0 p) (abs_nonneg _) hℓ.le)
          (mul_le_mul u1 (hB1 p) (abs_nonneg _) hℓ.le)
  have hFp : ∀ p k, F (p + lattice k) = F p := by
    intro p k
    simp only [hF, project_add_lattice, p0, p1]
  have hper1 : ∀ x y : ℝ, F (pl (x + 1, y)) = F (pl (x, y)) := fun x y => by
    have : pl (x + 1, y) = pl (x, y) + lattice ![1, 0] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  have hper2 : ∀ x y : ℝ, F (pl (x, y + 1)) = F (pl (x, y)) := fun x y => by
    have : pl (x, y + 1) = pl (x, y) + lattice ![0, 1] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  rw [integral_unitCell_pl]
  rw [cell_translate (f := fun y => F (pl y)) (hFm.comp continuous_pl.measurable)
    (fun y => hFb (pl y)) hper1 hper2 c₀]
  have hJ : ∀ y ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2),
      F (pl (c₀ + y)) = σ * ((TB (ℓ / 2)).indicator
            (fun y => -(2 * y.2) * Θ0 (pl c₀ + pl y)) y +
          (LR (ℓ / 2)).indicator
            (fun y => 2 * y.1 * Θ1 (pl c₀ + pl y)) y) := by
    intro y hy
    have hcen := centered_pl c₀ y hy.1 hy.2
    have hT : turnField a₁ a₂ ℓ ccw (project (pl (c₀ + y))) = uField ℓ σ y := by
      rw [turnField_eq]
      exact congrArg (uField ℓ σ) hcen
    show (turnField a₁ a₂ ℓ ccw (project (pl (c₀ + y)))) 0 * Θ0 (pl (c₀ + y)) +
      (turnField a₁ a₂ ℓ ccw (project (pl (c₀ + y)))) 1 * Θ1 (pl (c₀ + y)) = _
    rw [hT]
    simp only [uField_zero, uField_one, pl_add]
    classical
    simp only [indicator_apply]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) hJ,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_const_mul]
  intro y hy
  have : (TB (ℓ / 2)).indicator (fun y => -(2 * y.2) * Θ0 (pl c₀ + pl y)) y +
      (LR (ℓ / 2)).indicator (fun y => 2 * y.1 * Θ1 (pl c₀ + pl y)) y = 0 := by
    rw [indicator_of_notMem (fun h => hy (TB_subset_J hℓ1 h)),
      indicator_of_notMem (fun h => hy (LR_subset_J hℓ1 h)), add_zero]
  rw [this, mul_zero]

end Superexponential
