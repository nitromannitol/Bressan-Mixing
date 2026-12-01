import Superexponential.TurnFieldTorus

/-!
# Lemma A.1 for turns: the turn field is divergence-free with `|Dv|(𝕋²) ≤ 8 ℓ²`

The static properties of the field of a turn (`TurnFieldStatic`): it is measurable, bounded by `ℓ`,
divergence-free in the sense of distributions, and its distributional derivative has total
variation at most `8 ℓ²`. The computation is done in coordinates centered at the center of the
square (`TurnFieldSlices.lean`, `TurnFieldCore.lean`), and transferred to the unit cell of the
torus in `TurnFieldTorus.lean`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential

open TurnSlices Smoothing.FlowDivergence

theorem contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 f := h.of_le (by exact_mod_cast le_top)

theorem fderiv_apply_eq {φ : Plane → ℝ} (p u : Plane) :
    fderiv ℝ φ p u = u 0 * fderiv ℝ φ p e₀ + u 1 * fderiv ℝ φ p e₁ := by
  have hu : u = u 0 • e₀ + u 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  calc fderiv ℝ φ p u = fderiv ℝ φ p (u 0 • e₀ + u 1 • e₁) := by rw [← hu]
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The turn field is divergence-free. -/
theorem divergenceFree_turnField (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    DivergenceFree (turnField a₁ a₂ ℓ ccw) := by
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := contDiff_one_of_infty hφ.1
  have c0 : Continuous fun p => fderiv ℝ φ p e₀ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 : Continuous fun p => fderiv ℝ φ p e₁ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have p0 : ∀ p k, fderiv ℝ φ (p + lattice k) e₀ = fderiv ℝ φ p e₀ := fun p k => by
    rw [fderiv_periodic_of_periodic hφ.2 p k]
  have p1 : ∀ p k, fderiv ℝ φ (p + lattice k) e₁ = fderiv ℝ φ p e₁ := fun p k => by
    rw [fderiv_periodic_of_periodic hφ.2 p k]
  have e : ∀ p, fderiv ℝ φ p (turnField a₁ a₂ ℓ ccw (project p)) =
      (turnField a₁ a₂ ℓ ccw (project p)) 0 * fderiv ℝ φ p e₀ +
        (turnField a₁ a₂ ℓ ccw (project p)) 1 * fderiv ℝ φ p e₁ := fun p => fderiv_apply_eq _ _
  simp_rw [e]
  rw [integral_pairing a₁ a₂ ℓ ccw hℓ hℓ1 c0 c1 p0 p1]
  have := divFree_core (c1fun_of_contDiff hφ1 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2))) (L := ℓ / 2)
    (by positivity)
  rw [this, mul_zero]


theorem fderiv_proj {ψ : Plane → Plane} (hψ : Differentiable ℝ ψ) (j : Fin 2) (p u : Plane) :
    fderiv ℝ (fun q => ψ q j) p u = (fderiv ℝ ψ p u) j := by
  have := ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt.comp p (hψ p).hasFDerivAt)
  exact congrArg (fun L => L u) this.fderiv

theorem divergence_eq_columns (ψ : Plane → Plane) (p : Plane) :
    divergence ψ p = (fderiv ℝ ψ p e₀) 0 + (fderiv ℝ ψ p e₁) 1 := by
  rw [divergence, trace_columns]

theorem continuous_divergence {ψ : Plane → Plane} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (divergence ψ) := by
  have : divergence ψ = fun p => (fderiv ℝ ψ p e₀) 0 + (fderiv ℝ ψ p e₁) 1 :=
    funext (divergence_eq_columns ψ)
  rw [this]
  have cD := hψ.continuous_fderiv one_ne_zero
  exact ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
      (cD.clm_apply continuous_const)).add
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
      (cD.clm_apply continuous_const))

theorem norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- The total variation of the turn field is at most `8 ℓ²`. -/
theorem totalVariation_turnField (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    totalVariation (turnField a₁ a₂ ℓ ccw) ≤ ENNReal.ofReal (8 * ℓ ^ 2) := by
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
  have hψ1 : ∀ i, ContDiff ℝ 1 (ψ i) := fun i => contDiff_one_of_infty (hψ i).1
  have hψd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ1 i).differentiable one_ne_zero
  have c0 := continuous_divergence (hψ1 0)
  have c1 := continuous_divergence (hψ1 1)
  have per : ∀ i p k, divergence (ψ i) (p + lattice k) = divergence (ψ i) p := fun i p k => by
    rw [divergence, divergence, fderiv_periodic_of_periodic (hψ i).2 p k]
  simp only [Fin.sum_univ_two]
  rw [integral_pairing a₁ a₂ ℓ ccw hℓ hℓ1 c0 c1 (per 0) (per 1)]
  have ediv : ∀ i p, divergence (ψ i) p = fderiv ℝ (fun q => ψ i q 0) p e₀ +
      fderiv ℝ (fun q => ψ i q 1) p e₁ := fun i p => by
    rw [divergence_eq_columns, fderiv_proj (hψd i), fderiv_proj (hψd i)]
  simp_rw [ediv]
  have hb' : ∀ y, (ψ 0 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) 0 ^ 2 +
      (ψ 0 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) 1 ^ 2 +
      (ψ 1 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) 0 ^ 2 +
      (ψ 1 (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)) 1 ^ 2 ≤ 1 := fun y => by
    have := hb (pl (a₁ + ℓ / 2, a₂ + ℓ / 2) + pl y)
    simp only [Fin.sum_univ_two, norm_sq_plane] at this
    linarith
  have key := tv_core_aux
    (c1fun_of_contDiff (g := fun q => ψ 0 q 0)
      (by exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 0))
      (pl (a₁ + ℓ / 2, a₂ + ℓ / 2)))
    (c1fun_of_contDiff (g := fun q => ψ 0 q 1)
      (by exact (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 0))
      (pl (a₁ + ℓ / 2, a₂ + ℓ / 2)))
    (c1fun_of_contDiff (g := fun q => ψ 1 q 0)
      (by exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 1))
      (pl (a₁ + ℓ / 2, a₂ + ℓ / 2)))
    (c1fun_of_contDiff (g := fun q => ψ 1 q 1)
      (by exact (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 1))
      (pl (a₁ + ℓ / 2, a₂ + ℓ / 2)))
    hb' (L := ℓ / 2) (by positivity)
  have hσ := abs_sigma ccw
  generalize (if ccw then (1 : ℝ) else -1) = σ at hσ ⊢
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, hσ, one_mul]
  exact key.trans (le_of_eq (by ring))

/-- The static properties of the field of a turn (Lemma A.1 for turns): the field is measurable,
bounded by `ℓ`, divergence-free, with `|Dv|(𝕋²) ≤ 8 ℓ²`. -/
theorem turnFieldStatic : TurnFieldStatic := by
  intro a₁ a₂ ℓ ccw hℓ hℓ1
  refine ⟨measurable_turnField a₁ a₂ ℓ ccw, fun z => ?_,
    divergenceFree_turnField a₁ a₂ ℓ ccw hℓ hℓ1, totalVariation_turnField a₁ a₂ ℓ ccw hℓ hℓ1⟩
  rw [turnField_eq]
  exact norm_uField_le ℓ _ hℓ.le (abs_sigma ccw) _

end Superexponential
