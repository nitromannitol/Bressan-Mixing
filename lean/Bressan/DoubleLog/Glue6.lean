import Bressan.DoubleLog.Glue5

/-! # Step 2 of Section 6: the `L¹` bound of `v - w`

`v - w = ∇^⊥ Q` is a locally finite sum of the pieces `∇^⊥ P_{(ℓ,k)}`, and `∇^⊥ P_ℓ = θ verr + q ∇^⊥ θ`
on `B_{5ρ}`. The Poincaré inequality of the paper bounds the `L¹` norm of `q` on `B_{3ρ}` by `12ρ`
times that of `verr = ∇^⊥ q`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

namespace GlueData

variable {N : ℕ} {ρ : ℝ} {ξ : Plane} {v : Plane → Plane} {β : ℝ → ℝ} (D : GlueData N ρ ξ v)

/-- The bound for the norm of `∇ P_ℓ`: `|verr| + (3/ρ) |q|` on `B_{3ρ}(y_ℓ)`. -/
def Gr (ℓ : Fin N × Fin N) (x : Plane) : ℝ :=
  (Metric.ball (gridPt ξ ρ ℓ) (3 * ρ)).indicator
    (fun x => ‖D.verr ℓ x‖ + 3 / ρ * |D.q ℓ x|) x

/-- `Gr` as a nonnegative extended real. -/
def Gl (ℓ : Fin N × Fin N) (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (D.Gr ℓ x)

variable (h : BumpSpec β) (hρ0 : 0 < ρ)
include h hρ0

theorem fderiv_Pl_eq_zero (ℓ : Fin N × Fin N) {x : Plane} (hx : 5 / 2 * ρ < ‖x - gridPt ξ ρ ℓ‖) :
    fderiv ℝ (D.Pl β ℓ) x = 0 := by
  have hopen : IsOpen {x : Plane | 5 / 2 * ρ < ‖x - gridPt ξ ρ ℓ‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have : D.Pl β ℓ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact D.Pl_eq_zero h hρ0 ℓ hz.le
  rw [this.fderiv_eq]
  simp

theorem enorm_fderiv_Pl_le (ℓ : Fin N × Fin N) (x : Plane) :
    ‖fderiv ℝ (D.Pl β ℓ) x‖ₑ ≤ D.Gl ℓ x := by
  by_cases hx : x ∈ Metric.ball (gridPt ξ ρ ℓ) (3 * ρ)
  · unfold Gl Gr
    rw [Set.indicator_of_mem hx]
    have hx5 : x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ) :=
      Metric.ball_subset_ball (by linarith) hx
    have hf : ‖fderiv ℝ (D.Pl β ℓ) x‖ =
        ‖glueBump β ρ (gridPt ξ ρ ℓ) x • D.verr ℓ x + glueRot β ρ (gridPt ξ ρ ℓ) (D.q ℓ) x‖ := by
      rw [← D.perpv_fderiv_Pl h ℓ hx5, norm_perpv]
    have hth0 := glueBump_nonneg (β := β) (ρ := ρ) (y := gridPt ξ ρ ℓ) h x
    have hth1 := glueBump_le_one (β := β) (ρ := ρ) (y := gridPt ξ ρ ℓ) h x
    have hreal : ‖fderiv ℝ (D.Pl β ℓ) x‖ ≤ ‖D.verr ℓ x‖ + 3 / ρ * |D.q ℓ x| := by
      rw [hf]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hth0]
        exact mul_le_of_le_one_left (norm_nonneg _) hth1
      · unfold glueRot
        rw [norm_smul, Real.norm_eq_abs, norm_perpv, mul_comm]
        exact mul_le_mul (fderiv_glueBump_bound h hρ0 x) le_rfl (abs_nonneg _) (by positivity)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hreal
  · unfold Gl Gr
    rw [Set.indicator_of_notMem hx]
    have : 5 / 2 * ρ < ‖x - gridPt ξ ρ ℓ‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      linarith
    rw [D.fderiv_Pl_eq_zero h hρ0 ℓ this, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

omit h in
theorem measurable_Gl (ℓ : Fin N × Fin N) : Measurable (D.Gl ℓ) := by
  classical
  refine ENNReal.measurable_ofReal.comp ?_
  have hsub : Metric.ball (gridPt ξ ρ ℓ) (3 * ρ) ⊆ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have hc : ContinuousOn (fun x => ‖D.verr ℓ x‖ + 3 / ρ * |D.q ℓ x|)
      (Metric.ball (gridPt ξ ρ ℓ) (3 * ρ)) :=
    (((D.loc ℓ).hverr.continuousOn.mono hsub).norm).add
      (continuousOn_const.mul ((D.loc ℓ).hq.continuousOn.mono hsub).abs)
  have := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
    Metric.isOpen_ball.measurableSet
  convert this using 1
  funext x
  simp [Gr, Set.indicator, Set.piecewise]

omit h in
/-- The `L¹` norm of the bound for one grid point: `‖verr‖` and the Poincaré inequality for `q`. -/
theorem lintegral_Gl_le (ℓ : Fin N × Fin N) {K : ℝ}
    (hK : ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ), ‖D.verr ℓ x‖ₑ ≤ ENNReal.ofReal K) :
    ∫⁻ x, D.Gl ℓ x ≤ ENNReal.ofReal (37 * K) := by
  classical
  have h35 : 3 * ρ ≤ 5 * ρ := by linarith [hρ0]
  have h35' : 3 * ρ < 5 * ρ := by linarith [hρ0]
  set y := gridPt ξ ρ ℓ with hy
  set B := Metric.ball y (3 * ρ) with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hsub : B ⊆ Metric.ball y (5 * ρ) := Metric.ball_subset_ball h35
  have hcl : Metric.closedBall y (3 * ρ) ⊆ Metric.ball y (5 * ρ) :=
    Metric.closedBall_subset_ball h35'
  have hq := (D.loc ℓ).hq
  have hqv := (D.loc ℓ).hqv
  have hcomp : IsCompact (Metric.closedBall y (3 * ρ)) := isCompact_closedBall y _
  have hqint : IntegrableOn (D.q ℓ) B :=
    ((hq.continuousOn.mono hcl).integrableOn_compact hcomp).mono_set Metric.ball_subset_closedBall
  have hdq : ContinuousOn (fun x => ‖fderiv ℝ (D.q ℓ) x‖) (Metric.closedBall y (3 * ρ)) :=
    ((hq.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hcl).norm
  have hdqint : IntegrableOn (fun x => ‖fderiv ℝ (D.q ℓ) x‖) B :=
    (hdq.integrableOn_compact hcomp).mono_set Metric.ball_subset_closedBall
  have hP := poincare_ball (q := D.q ℓ) (U := Metric.ball y (5 * ρ)) (y := y) (R := 3 * ρ)
    (by linarith [hρ0]) Metric.isOpen_ball hcl (hq.of_le (by simp)) (D.loc ℓ).hmean
  -- the two lower integrals
  have hnorm : ∀ x ∈ B, ‖D.verr ℓ x‖ = ‖fderiv ℝ (D.q ℓ) x‖ := fun x hx => by
    rw [hqv x (hsub hx), norm_perpv]
  have hE : ∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖ ≤ ENNReal.ofReal K := by
    refine le_trans ?_ hK
    calc _ = ∫⁻ x in B, ‖D.verr ℓ x‖ₑ := by
          refine setLIntegral_congr_fun hBm fun x hx => ?_
          rw [← ofReal_norm, hnorm x hx]
      _ ≤ _ := lintegral_mono_set hsub
  have hqe : ∫⁻ x in B, ENNReal.ofReal |D.q ℓ x| ≤
      ENNReal.ofReal (12 * ρ) * ∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdqint (Eventually.of_forall fun _ => norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hqint.abs (Eventually.of_forall fun _ => abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hP
    rw [show (2 * (2 * (3 * ρ))) = 12 * ρ by ring] at this
    exact this
  have hGl : ∫⁻ x, D.Gl ℓ x = (∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖) +
      ENNReal.ofReal (3 / ρ) * ∫⁻ x in B, ENNReal.ofReal |D.q ℓ x| := by
    have h1 : ∀ x, D.Gl ℓ x = B.indicator (fun x => ENNReal.ofReal (‖D.verr ℓ x‖ +
        3 / ρ * |D.q ℓ x|)) x := by
      intro x
      unfold Gl Gr
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
    simp only [h1]
    rw [lintegral_indicator hBm]
    have h2 : ∫⁻ x in B, ENNReal.ofReal (‖D.verr ℓ x‖ + 3 / ρ * |D.q ℓ x|) =
        ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖ +
          ENNReal.ofReal (3 / ρ) * ENNReal.ofReal |D.q ℓ x|) := by
      refine setLIntegral_congr_fun hBm fun x hx => ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (by positivity),
        hnorm x hx]
    rw [h2, lintegral_add_left' ((hdq.mono Metric.ball_subset_closedBall).aemeasurable hBm).ennreal_ofReal,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hGl]
  calc _ ≤ (∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖) +
        ENNReal.ofReal (3 / ρ) * (ENNReal.ofReal (12 * ρ) *
          ∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖) := by gcongr
    _ = ENNReal.ofReal 37 * ∫⁻ x in B, ENNReal.ofReal ‖fderiv ℝ (D.q ℓ) x‖ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : 3 / ρ * (12 * ρ) = 36 := by field_simp; ring
        rw [this, show (ENNReal.ofReal 37) = 1 + ENNReal.ofReal 36 by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num,
          add_mul, one_mul]
    _ ≤ ENNReal.ofReal 37 * ENNReal.ofReal K := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]

theorem enorm_sub_wf_le (hN : 0 < N) (hρ : 2 * ρ * N = 1) (x : Plane) :
    ‖v x - D.wf β x‖ₑ ≤ ∑' p : GluePieceIdx N, D.Gl p.1 (x + lattice p.2) := by
  have hev := D.eventually_Pp_zero h hρ0 hN hρ (z := x) (x := x) (by simp; positivity)
  rw [show v x - D.wf β x = perpv (fderiv ℝ (D.Qf β) x) by unfold wf; abel,
    D.fderiv_Qf h hρ0 hev]
  simp only [perpv_sum]
  refine (enorm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (ENNReal.sum_le_tsum _)
  rw [← ofReal_norm, norm_perpv, ofReal_norm]
  have : fderiv ℝ (D.Pp β p) x = fderiv ℝ (D.Pl β p.1) (x + lattice p.2) := by
    unfold Pp
    exact fderiv_comp_add_right (f := D.Pl β p.1) (lattice p.2)
  rw [this]
  exact D.enorm_fderiv_Pl_le h hρ0 _ _

/-- The `L¹` bound of `v - w` over the cell. -/
theorem lintegral_sub_wf_le (hN : 0 < N) (hρ : 2 * ρ * N = 1) (K : Fin N × Fin N → ℝ)
    (hK0 : ∀ ℓ, 0 ≤ K ℓ)
    (hK : ∀ ℓ, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ), ‖D.verr ℓ x‖ₑ ≤ ENNReal.ofReal (K ℓ)) :
    ∫⁻ x in unitCell, ‖v x - D.wf β x‖ₑ ≤ ENNReal.ofReal (∑ ℓ, 37 * K ℓ) := by
  classical
  have h1 : ∫⁻ x in unitCell, ‖v x - D.wf β x‖ₑ ≤
      ∫⁻ x in unitCell, ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ, D.Gl ℓ (x + lattice k) := by
    refine lintegral_mono fun x => (D.enorm_sub_wf_le h hρ0 hN hρ x).trans (le_of_eq ?_)
    rw [ENNReal.tsum_prod (f := fun (ℓ : Fin N × Fin N) (k : Fin 2 → ℤ) =>
      D.Gl ℓ (x + lattice k)),
      tsum_fintype (L := SummationFilter.unconditional (Fin N × Fin N))]
  refine h1.trans ?_
  have hmk : ∀ ℓ : Fin N × Fin N, Measurable fun x : Plane =>
      ∑' k : Fin 2 → ℤ, D.Gl ℓ (x + lattice k) := fun ℓ =>
    Measurable.tsum fun k =>
      (D.measurable_Gl hρ0 ℓ).comp (measurable_id.add_const (lattice k) : Measurable fun x : Plane => x + lattice k)
  rw [lintegral_finsetSum _ fun ℓ _ => hmk ℓ]
  rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ => by have := hK0 ℓ; positivity]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [lintegral_cell_tsum_shift (D.measurable_Gl hρ0 ℓ)]
  exact D.lintegral_Gl_le hρ0 ℓ (hK ℓ)

end GlueData

end Bressan.DoubleLog
