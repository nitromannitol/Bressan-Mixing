import Bressan.DoubleLog.DecompFrame
import Bressan.DoubleLog.ShearSplit

/-! # Transport to the frame of Proposition 8

For `y₀` and an orthonormal pair `(e, n)` let `R x = y₀ + x₁ e + x₂ n` (`frameMap`) and
`S y = (⟨y − y₀, e⟩, ⟨y − y₀, n⟩)` (`frameCoord`). They are inverse affine isometries of the plane,
hence measure preserving. For a field `v` the components `V_c x = ⟨v (R x), c⟩` (`compV`) are the
functions `V₁, V₂` of the proof of Proposition 8, and for functions `A₁, A₂` the field
`compField A₁ A₂ y = A₁ (S y) e + A₂ (S y) n` brings `(A₁, A₂)` back to the original coordinates.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- `R x = y₀ + x₁ e + x₂ n`. -/
def frameMap (y₀ e n : Plane) (x : Plane) : Plane := y₀ + x 0 • e + x 1 • n

/-- `S y = (⟨y − y₀, e⟩, ⟨y − y₀, n⟩)`. -/
def frameCoord (y₀ e n : Plane) (y : Plane) : Plane :=
  WithLp.toLp 2 ![inner ℝ (y - y₀) e, inner ℝ (y - y₀) n]

/-- The component `x ↦ ⟨v (R x), c⟩` of a field `v` in the frame. -/
def compV (v : Plane → Plane) (y₀ e n c : Plane) (x : Plane) : ℝ :=
  inner ℝ (v (frameMap y₀ e n x)) c

/-- The field `y ↦ A₁ (S y) e + A₂ (S y) n`. -/
def compField (y₀ e n : Plane) (A₁ A₂ : Plane → ℝ) (y : Plane) : Plane :=
  A₁ (frameCoord y₀ e n y) • e + A₂ (frameCoord y₀ e n y) • n

variable {y₀ e n : Plane}

/-! ## The maps `R` and `S` -/

/-- The linear part `x ↦ x₁ e + x₂ n` of `frameMap`. -/
def frameLin (e n : Plane) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight e +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight n

theorem frameLin_apply (x : Plane) : frameLin e n x = x 0 • e + x 1 • n := by
  simp [frameLin]

theorem frameMap_eq : frameMap y₀ e n = fun x => y₀ + frameLin e n x := by
  funext x
  simp [frameMap, frameLin_apply, add_assoc]

theorem frameLin_single_zero : frameLin e n (EuclideanSpace.single 0 1) = e := by
  simp [frameLin_apply]

theorem frameLin_single_one : frameLin e n (EuclideanSpace.single 1 1) = n := by
  simp [frameLin_apply]

theorem norm_frameLin (h : OrthoPair e n) (x : Plane) : ‖frameLin e n x‖ = ‖x‖ := by
  rw [frameLin_apply, norm_smul_add_smul h, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [sq_abs]

/-- The linear isometry equivalence with linear part `frameLin`. -/
def frameIso (h : OrthoPair e n) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (frameLin e n).toLinearMap
      norm_map' := norm_frameLin h } rfl

theorem frameIso_apply (h : OrthoPair e n) (x : Plane) : frameIso h x = frameLin e n x := rfl

theorem frameCoord_apply_zero (y : Plane) : frameCoord y₀ e n y 0 = inner ℝ (y - y₀) e := by
  simp [frameCoord]

theorem frameCoord_apply_one (y : Plane) : frameCoord y₀ e n y 1 = inner ℝ (y - y₀) n := by
  simp [frameCoord]

theorem frameCoord_frameMap (h : OrthoPair e n) (x : Plane) :
    frameCoord y₀ e n (frameMap y₀ e n x) = x := by
  obtain ⟨he, hn, hen⟩ := h
  have hne : inner ℝ n e = 0 := by rw [real_inner_comm]; exact hen
  have hs : frameMap y₀ e n x - y₀ = x 0 • e + x 1 • n := by
    simp only [frameMap]; abel
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, frameCoord_apply_zero, hs, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hne]
    simp
  · simp only [Fin.mk_one, frameCoord_apply_one, hs, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, hen]
    simp

theorem frameMap_frameCoord (h : OrthoPair e n) (y : Plane) :
    frameMap y₀ e n (frameCoord y₀ e n y) = y := by
  have := eq_inner_smul_add h (y - y₀)
  rw [frameMap, frameCoord_apply_zero, frameCoord_apply_one, add_assoc, ← this]
  abel

theorem frameMap_zero : frameMap y₀ e n 0 = y₀ := by
  simp [frameMap]

theorem dist_frameMap (h : OrthoPair e n) (x x' : Plane) :
    dist (frameMap y₀ e n x) (frameMap y₀ e n x') = dist x x' := by
  rw [frameMap_eq]
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, norm_frameLin h]

theorem frameMap_preimage_ball (h : OrthoPair e n) (ρ : ℝ) :
    frameMap y₀ e n ⁻¹' Metric.ball y₀ ρ = Metric.ball 0 ρ := by
  ext x
  have := dist_frameMap (y₀ := y₀) h x 0
  rw [frameMap_zero] at this
  simp [this]

theorem frameCoord_preimage_ball (h : OrthoPair e n) (ρ : ℝ) :
    frameCoord y₀ e n ⁻¹' Metric.ball 0 ρ = Metric.ball y₀ ρ := by
  ext y
  have := dist_frameMap (y₀ := y₀) h (frameCoord y₀ e n y) 0
  rw [frameMap_zero, frameMap_frameCoord h] at this
  simp only [mem_preimage, Metric.mem_ball, this]

theorem measurePreserving_frameMap (h : OrthoPair e n) :
    MeasurePreserving (frameMap y₀ e n) volume volume := by
  rw [frameMap_eq]
  exact (measurePreserving_add_left volume y₀).comp (frameIso h).measurePreserving

theorem measurePreserving_frameCoord (h : OrthoPair e n) :
    MeasurePreserving (frameCoord y₀ e n) volume volume := by
  have key : frameCoord y₀ e n = fun y => (frameIso h).symm (-y₀ + y) := by
    funext y
    apply (frameIso h).injective
    rw [LinearIsometryEquiv.apply_symm_apply, frameIso_apply]
    have := frameMap_frameCoord (y₀ := y₀) h y
    rw [frameMap_eq] at this
    simp only at this
    rw [eq_sub_iff_add_eq'.2 this]
    abel
  rw [key]
  exact (frameIso h).symm.measurePreserving.comp (measurePreserving_add_left volume (-y₀))

theorem continuous_frameMap : Continuous (frameMap y₀ e n) := by
  rw [frameMap_eq]; fun_prop

theorem contDiff_frameMap : ContDiff ℝ ∞ (frameMap y₀ e n) := by
  rw [frameMap_eq]; exact contDiff_const.add (frameLin e n).contDiff

theorem contDiff_frameCoord : ContDiff ℝ ∞ (frameCoord y₀ e n) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, frameCoord_apply_zero]
    exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  · simp only [Fin.mk_one, frameCoord_apply_one]
    exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-! ## Integrals -/

theorem measurableEmbedding_frameMap (h : OrthoPair e n) : MeasurableEmbedding (frameMap y₀ e n) := by
  have : Isometry (frameMap y₀ e n) :=
    Isometry.of_dist_eq (dist_frameMap h)
  exact this.isClosedEmbedding.measurableEmbedding

theorem setIntegral_ball_frameMap (h : OrthoPair e n) (F : Plane → ℝ) (ρ : ℝ) :
    ∫ x in Metric.ball 0 ρ, F (frameMap y₀ e n x) = ∫ y in Metric.ball y₀ ρ, F y := by
  rw [← frameMap_preimage_ball h]
  exact (measurePreserving_frameMap h).setIntegral_preimage_emb (measurableEmbedding_frameMap h) F _

theorem setLIntegral_ball_frameMap (h : OrthoPair e n) (F : Plane → ℝ≥0∞) (ρ : ℝ) :
    ∫⁻ x in Metric.ball 0 ρ, F (frameMap y₀ e n x) = ∫⁻ y in Metric.ball y₀ ρ, F y := by
  rw [← frameMap_preimage_ball h]
  exact (measurePreserving_frameMap h).setLIntegral_comp_preimage_emb
    (measurableEmbedding_frameMap h) F _

theorem setLIntegral_ball_frameCoord (h : OrthoPair e n) (G : Plane → ℝ≥0∞) (ρ : ℝ) :
    ∫⁻ y in Metric.ball y₀ ρ, G (frameCoord y₀ e n y) = ∫⁻ x in Metric.ball 0 ρ, G x := by
  have := setLIntegral_ball_frameMap (y₀ := y₀) h (fun y => G (frameCoord y₀ e n y)) ρ
  simp only [frameCoord_frameMap h] at this
  exact this.symm

/-! ## Small sets -/

theorem ball_subset_openSquare (a : ℝ) : Metric.ball (0 : Plane) a ⊆ openSquare a := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 := PiLp.norm_apply_le x 0
  have h1 := PiLp.norm_apply_le x 1
  exact ⟨lt_of_le_of_lt h0 hx, lt_of_le_of_lt h1 hx⟩

theorem openSquare_subset_ball (a : ℝ) : openSquare a ⊆ Metric.ball (0 : Plane) (2 * a) := by
  rintro x ⟨h0, h1⟩
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hle : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ |x 0| + |x 1| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  linarith

theorem frameCoord_mem_openSquare (h : OrthoPair e n) {a : ℝ} {y : Plane}
    (hy : y ∈ Metric.ball y₀ a) : frameCoord y₀ e n y ∈ openSquare a := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact ⟨by rw [frameCoord_apply_zero]; exact lt_of_le_of_lt (abs_inner_le_norm_of h.1 _) hy,
    by rw [frameCoord_apply_one]; exact lt_of_le_of_lt (abs_inner_le_norm_of h.2.1 _) hy⟩

/-! ## Components of a field -/

theorem compV_frameCoord (h : OrthoPair e n) (v : Plane → Plane) (c y : Plane) :
    compV v y₀ e n c (frameCoord y₀ e n y) = inner ℝ (v y) c := by
  simp [compV, frameMap_frameCoord h]

theorem contDiff_compV {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) (c : Plane) :
    ContDiff ℝ ∞ (compV v y₀ e n c) :=
  (hv.comp contDiff_frameMap).inner ℝ contDiff_const

theorem contDiff_pd_dec {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasFDerivAt_frameMap (x : Plane) : HasFDerivAt (frameMap y₀ e n) (frameLin e n) x := by
  rw [frameMap_eq]; exact (frameLin e n).hasFDerivAt.const_add y₀

theorem norm_frameLin_le (h : OrthoPair e n) : ‖frameLin e n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [norm_frameLin h])

theorem hasFDerivAt_compV (hv : ContDiff ℝ ∞ v) (c x : Plane) :
    HasFDerivAt (compV v y₀ e n c)
      ((innerSL ℝ c).comp ((fderiv ℝ v (frameMap y₀ e n x)).comp (frameLin e n))) x := by
  have hd : DifferentiableAt ℝ v (frameMap y₀ e n x) :=
    (hv.differentiable (by simp)).differentiableAt
  have h1 := hd.hasFDerivAt.comp x (hasFDerivAt_frameMap (y₀ := y₀) (e := e) (n := n) x)
  have h2 := (innerSL ℝ c).hasFDerivAt.comp x h1
  have hfun : compV v y₀ e n c = ⇑(innerSL ℝ c) ∘ v ∘ frameMap y₀ e n := by
    funext z
    simp [compV, real_inner_comm]
  rw [hfun]
  exact h2

theorem fderiv_compV (hv : ContDiff ℝ ∞ v) (c x : Plane) :
    fderiv ℝ (compV v y₀ e n c) x =
      (innerSL ℝ c).comp ((fderiv ℝ v (frameMap y₀ e n x)).comp (frameLin e n)) :=
  (hasFDerivAt_compV hv c x).fderiv

theorem pd_compV (hv : ContDiff ℝ ∞ v) (c x : Plane) (i : Fin 2) :
    pd i (compV v y₀ e n c) x =
      inner ℝ (fderiv ℝ v (frameMap y₀ e n x) (frameLin e n (EuclideanSpace.single i 1))) c := by
  simp [pd, fderiv_compV hv, real_inner_comm]

theorem pd_zero_compV (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) (c x : Plane) :
    pd 0 (compV v y₀ e n c) x = inner ℝ (fderiv ℝ v (frameMap y₀ e n x) e) c := by
  have _ := h
  rw [pd_compV hv, frameLin_single_zero]

theorem pd_one_compV (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) (c x : Plane) :
    pd 1 (compV v y₀ e n c) x = inner ℝ (fderiv ℝ v (frameMap y₀ e n x) n) c := by
  have _ := h
  rw [pd_compV hv, frameLin_single_one]

/-- Chain rule bound for `x ↦ Ξ (g (R x))` with `‖Ξ‖ ≤ 1`. -/
theorem norm_fderiv_clm_comp_frameMap_le (h : OrthoPair e n) {g : Plane → (Plane →L[ℝ] Plane)}
    (hg : Differentiable ℝ g) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ξ : (Plane →L[ℝ] Plane) →L[ℝ] F) (hΞ : ‖Ξ‖ ≤ 1) (x : Plane) :
    ‖fderiv ℝ (fun x => Ξ (g (frameMap y₀ e n x))) x‖ ≤ ‖fderiv ℝ g (frameMap y₀ e n x)‖ := by
  have h1 := (hg (frameMap y₀ e n x)).hasFDerivAt.comp x
    (hasFDerivAt_frameMap (y₀ := y₀) (e := e) (n := n) x)
  have h2 := Ξ.hasFDerivAt.comp x h1
  rw [show (fun x => Ξ (g (frameMap y₀ e n x))) = Ξ ∘ g ∘ frameMap y₀ e n from rfl, h2.fderiv]
  calc ‖Ξ.comp ((fderiv ℝ g (frameMap y₀ e n x)).comp (frameLin e n))‖
      ≤ ‖Ξ‖ * ‖(fderiv ℝ g (frameMap y₀ e n x)).comp (frameLin e n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ g (frameMap y₀ e n x)‖ * 1) := by
        gcongr
        · exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
            (by gcongr; exact norm_frameLin_le h)
    _ = _ := by ring

theorem norm_fderiv_compV_le (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {c : Plane} (hc : ‖c‖ = 1) (x : Plane) :
    ‖fderiv ℝ (compV v y₀ e n c) x‖ ≤ gradientSize (fderiv ℝ v (frameMap y₀ e n x)) := by
  rw [fderiv_compV hv]
  apply ContinuousLinearMap.opNorm_le_bound _ (gradientSize_nonneg _)
  intro w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  calc ‖inner ℝ c (fderiv ℝ v (frameMap y₀ e n x) (frameLin e n w))‖
      ≤ ‖c‖ * ‖fderiv ℝ v (frameMap y₀ e n x) (frameLin e n w)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (gradientSize (fderiv ℝ v (frameMap y₀ e n x)) * ‖w‖) := by
        rw [hc]
        gcongr
        calc _ ≤ gradientSize (fderiv ℝ v (frameMap y₀ e n x)) * ‖frameLin e n w‖ :=
              norm_apply_le_gradientSize _ _
          _ = _ := by rw [norm_frameLin h]
    _ = _ := by ring

/-- The linear map `B ↦ ⟨c, B (L ·)⟩`. -/
def compCLM (e n c : Plane) : (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane Plane ℝ (innerSL ℝ c)).comp
    ((ContinuousLinearMap.compL ℝ Plane Plane Plane).flip (frameLin e n))

theorem compCLM_apply (B : Plane →L[ℝ] Plane) :
    compCLM e n c B = (innerSL ℝ c).comp (B.comp (frameLin e n)) := rfl

theorem norm_compCLM_le (h : OrthoPair e n) {c : Plane} (hc : ‖c‖ = 1) : ‖compCLM e n c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [compCLM_apply]
  calc ‖(innerSL ℝ c).comp (B.comp (frameLin e n))‖
      ≤ ‖innerSL ℝ c‖ * ‖B.comp (frameLin e n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * 1) := by
        rw [innerSL_apply_norm, hc]
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact norm_frameLin_le h)
    _ = _ := by ring

theorem norm_fderiv_fderiv_compV_le (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {c : Plane} (hc : ‖c‖ = 1) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (compV v y₀ e n c)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (frameMap y₀ e n x)‖ := by
  have hfun : fderiv ℝ (compV v y₀ e n c) =
      fun x => compCLM e n c (fderiv ℝ v (frameMap y₀ e n x)) := by
    funext x; rw [fderiv_compV hv]; rfl
  rw [hfun]
  exact norm_fderiv_clm_comp_frameMap_le h
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _ (norm_compCLM_le h hc) x

/-- The linear map `B ↦ ⟨c, B (L eᵢ)⟩`. -/
def pdCLM (e n c : Plane) (i : Fin 2) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (innerSL ℝ c).comp (ContinuousLinearMap.apply ℝ Plane (frameLin e n (EuclideanSpace.single i 1)))

theorem norm_pdCLM_le (h : OrthoPair e n) {c : Plane} (hc : ‖c‖ = 1) (i : Fin 2) :
    ‖pdCLM e n c i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  simp only [pdCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply]
  calc ‖inner ℝ c (B (frameLin e n (EuclideanSpace.single i 1)))‖
      ≤ ‖c‖ * ‖B (frameLin e n (EuclideanSpace.single i 1))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖B‖ * 1) := by
        rw [hc]
        gcongr
        calc _ ≤ ‖B‖ * ‖frameLin e n (EuclideanSpace.single i 1)‖ := B.le_opNorm _
          _ = _ := by simp [norm_frameLin h]
    _ = _ := by ring

theorem norm_fderiv_pd_compV_le (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {c : Plane} (hc : ‖c‖ = 1) (i : Fin 2) (x : Plane) :
    ‖fderiv ℝ (pd i (compV v y₀ e n c)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ v) (frameMap y₀ e n x)‖ := by
  have hfun : pd i (compV v y₀ e n c) =
      fun x => pdCLM e n c i (fderiv ℝ v (frameMap y₀ e n x)) := by
    funext x
    rw [pd_compV hv, real_inner_comm]
    rfl
  rw [hfun]
  exact norm_fderiv_clm_comp_frameMap_le h
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _ (norm_pdCLM_le h hc i) x

theorem divergence_eq_compV (h : OrthoPair e n) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    (x : Plane) :
    divergence v (frameMap y₀ e n x) =
      pd 0 (compV v y₀ e n e) x + pd 1 (compV v y₀ e n n) x := by
  rw [pd_zero_compV h hv, pd_one_compV h hv, divergence, trace_eq h, real_inner_comm,
    real_inner_comm (fderiv ℝ v (frameMap y₀ e n x) n)]

/-! ## Fields from components -/

theorem contDiff_compField {A₁ A₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ A₁) (h₂ : ContDiff ℝ ∞ A₂) :
    ContDiff ℝ ∞ (compField y₀ e n A₁ A₂) :=
  ((h₁.comp contDiff_frameCoord).smul contDiff_const).add
    ((h₂.comp contDiff_frameCoord).smul contDiff_const)

theorem compField_frameMap (h : OrthoPair e n) (A₁ A₂ : Plane → ℝ) (x : Plane) :
    compField y₀ e n A₁ A₂ (frameMap y₀ e n x) = A₁ x • e + A₂ x • n := by
  simp [compField, frameCoord_frameMap h]

theorem fderiv_compField_basis (h : OrthoPair e n) {A₁ A₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ A₁)
    (h₂ : ContDiff ℝ ∞ A₂) (x : Plane) (i : Fin 2) :
    fderiv ℝ (compField y₀ e n A₁ A₂) (frameMap y₀ e n x) (frameLin e n (EuclideanSpace.single i 1)) =
      pd i A₁ x • e + pd i A₂ x • n := by
  have hd : DifferentiableAt ℝ (compField y₀ e n A₁ A₂) (frameMap y₀ e n x) :=
    ((contDiff_compField h₁ h₂).differentiable (by simp)).differentiableAt
  have h1 := hd.hasFDerivAt.comp x (hasFDerivAt_frameMap (y₀ := y₀) (e := e) (n := n) x)
  have h2 : HasFDerivAt (fun x => A₁ x • e + A₂ x • n)
      ((fderiv ℝ A₁ x).smulRight e + (fderiv ℝ A₂ x).smulRight n) x :=
    ((h₁.differentiable (by simp) x).hasFDerivAt.smul_const e).add
      ((h₂.differentiable (by simp) x).hasFDerivAt.smul_const n)
  have h3 : (compField y₀ e n A₁ A₂ ∘ frameMap y₀ e n) = fun x => A₁ x • e + A₂ x • n := by
    funext x; exact compField_frameMap h A₁ A₂ x
  rw [h3] at h1
  have := congrArg (fun L => L (EuclideanSpace.single i 1)) (h1.unique h2)
  simpa [pd] using this

theorem divergence_compField (h : OrthoPair e n) {A₁ A₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ A₁)
    (h₂ : ContDiff ℝ ∞ A₂) (x : Plane) :
    divergence (compField y₀ e n A₁ A₂) (frameMap y₀ e n x) = pd 0 A₁ x + pd 1 A₂ x := by
  have e0 := fderiv_compField_basis (y₀ := y₀) h h₁ h₂ x 0
  have e1 := fderiv_compField_basis (y₀ := y₀) h h₁ h₂ x 1
  rw [frameLin_single_zero] at e0
  rw [frameLin_single_one] at e1
  obtain ⟨he, hn, hen⟩ := h
  have hne : inner ℝ n e = 0 := by rw [real_inner_comm]; exact hen
  rw [divergence, trace_eq ⟨he, hn, hen⟩, e0, e1]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, hn, hen, hne]
  ring

theorem gradientSize_fderiv_compField_sq (h : OrthoPair e n) {A₁ A₂ : Plane → ℝ}
    (h₁ : ContDiff ℝ ∞ A₁) (h₂ : ContDiff ℝ ∞ A₂) (x : Plane) :
    gradientSize (fderiv ℝ (compField y₀ e n A₁ A₂) (frameMap y₀ e n x)) ^ 2 =
      (pd 0 A₁ x) ^ 2 + (pd 1 A₁ x) ^ 2 + (pd 0 A₂ x) ^ 2 + (pd 1 A₂ x) ^ 2 := by
  have e0 := fderiv_compField_basis (y₀ := y₀) h h₁ h₂ x 0
  have e1 := fderiv_compField_basis (y₀ := y₀) h h₁ h₂ x 1
  rw [frameLin_single_zero] at e0
  rw [frameLin_single_one] at e1
  rw [gradientSize_sq_eq h, e0, e1, norm_smul_add_smul h, norm_smul_add_smul h,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

end Bressan.DoubleLog
