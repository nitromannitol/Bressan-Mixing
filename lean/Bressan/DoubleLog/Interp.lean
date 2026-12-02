import Bressan.DoubleLog.Cauchy

/-! # Lemma 6 of the paper: bounds on a function and on its conjugate Beurling transform

* `norm_le_interp` is Lemma 6(i): a Lipschitz function `g` of compact support, with values in a
  normed space, satisfies `‖g‖_∞ ≤ (3/2) γ^{2/3} ‖g‖₁^{1/3}`, where `γ` is the Lipschitz constant.
* `norm_beurling_le` is Lemma 6(ii), with the constant `10` in place of `5`:
  `|T g(z)| ≤ 10 γ^{2/3} ‖g‖₁^{1/3}` for `g` of class `C¹` with compact support and
  `‖Dg‖ ≤ γ`, where `T g = K * ∂_{z̄} g` is `beurling g`.

The proof of (ii) differs from the paper's, which uses the principal value. We write `T g(z)` in
polar coordinates about `z` (`integral_polar_weighted`), integrate by parts in the angle
(`integral_wt_angD`), and split the radial integral at a radius `R`: the disk of radius `R` contributes
at most `2γR` and the exterior at most `sup|g| + ‖g‖₁/(πR²)` (`norm_beurling_le_aux`). Then
`R = (‖g‖₁/γ)^{1/3}` and (i) give the bound `(3.5 + 1/π) γ^{2/3} ‖g‖₁^{1/3}`.
-/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace Bressan.DoubleLog

/-- Lemma 6(i). -/
theorem norm_le_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
    {γ : ℝ≥0} (hg : LipschitzWith γ g) (hc : HasCompactSupport g) (x : Plane) :
    ‖g x‖ ≤ 3/2 * (γ : ℝ) ^ (2/3 : ℝ) * (∫ y, ‖g y‖) ^ (1/3 : ℝ) := by
  set I : ℝ := ∫ y, ‖g y‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hgc : Continuous g := hg.continuous
  have hint : Integrable (fun y => ‖g y‖) := hgc.norm.integrable_of_hasCompactSupport hc.norm
  set a : ℝ := ‖g x‖ with ha
  have hrhs : 0 ≤ 3/2 * (γ : ℝ) ^ (2/3 : ℝ) * I ^ (1/3 : ℝ) := by positivity
  rcases (norm_nonneg (g x)).eq_or_lt with h0 | hpos
  · rw [← ha] at h0; rw [← h0]; exact hrhs
  rw [← ha] at hpos
  -- the case γ = 0 is impossible
  rcases (γ.2 : (0:ℝ) ≤ γ).eq_or_lt with hγ0 | hγpos
  · exfalso
    have hγ0' : γ = 0 := NNReal.coe_eq_zero.1 hγ0.symm
    obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport g := by
      by_contra h
      push Not at h
      exact hc.isCompact.ne_univ (eq_univ_iff_forall.2 h)
    have := hg.dist_le_mul x y
    rw [hγ0'] at this
    simp only [NNReal.coe_zero, zero_mul] at this
    have h1 : g x = g y := dist_le_zero.1 this
    rw [image_eq_zero_of_notMem_tsupport hy] at h1
    have : a = 0 := by rw [ha, h1]; simp
    linarith
  -- the main case
  have hρ : 0 < a / (2 * γ) := by positivity
  have hball : ∀ y ∈ Metric.ball x (a / (2 * γ)), a / 2 ≤ ‖g y‖ := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have h1 := hg.dist_le_mul x y
    rw [dist_comm] at hy
    have h2 : (γ : ℝ) * dist x y ≤ a / 2 := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * γ)).1 hy
      linarith
    have h3 : ‖g x‖ - ‖g y‖ ≤ ‖g x - g y‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm] at h3
    linarith
  have h1 : ∫ y in Metric.ball x (a / (2 * γ)), a / 2 ≤
      ∫ y in Metric.ball x (a / (2 * γ)), ‖g y‖ :=
    setIntegral_mono_on (integrableOn_const (by simp [ENNReal.mul_eq_top])) hint.integrableOn
      Metric.isOpen_ball.measurableSet hball
  have h2 : ∫ y in Metric.ball x (a / (2 * γ)), ‖g y‖ ≤ I :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  rw [setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
    ENNReal.toReal_ofReal Real.pi_pos.le] at h1
  have hγp : (0:ℝ) < γ := hγpos
  have key : a ^ 3 ≤ 27 / 8 * ((γ : ℝ) ^ 2 * I) := by
    have h3 : a / 2 * ((a / (2 * γ)) ^ 2 * Real.pi) ≤ I := by linarith [h1.trans h2]
    have h4 : a ^ 3 * Real.pi ≤ 8 * (γ : ℝ) ^ 2 * I := by
      have : a / 2 * ((a / (2 * γ)) ^ 2 * Real.pi) = a ^ 3 * Real.pi / (8 * (γ : ℝ) ^ 2) := by
        field_simp; ring
      rw [this, div_le_iff₀ (by positivity)] at h3
      linarith
    have h5 : 0 ≤ (γ : ℝ) ^ 2 * I := by positivity
    have := Real.pi_gt_three
    nlinarith [pow_pos hpos 3]
  -- take cube roots
  set b : ℝ := 3/2 * (γ : ℝ) ^ (2/3 : ℝ) * I ^ (1/3 : ℝ) with hb
  have hb3 : b ^ 3 = 27 / 8 * ((γ : ℝ) ^ 2 * I) := by
    have e1 : ((γ : ℝ) ^ (2/3 : ℝ)) ^ 3 = (γ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγp.le]; norm_num
    have e2 : (I ^ (1/3 : ℝ)) ^ 3 = I := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI0]; norm_num
    rw [hb, mul_pow, mul_pow, e1, e2]; ring
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt hrhs (by norm_num : (3:ℕ) ≠ 0)
  rw [hb3] at this
  linarith


/-! ## Lemma 6(ii) -/

theorem setIntegral_polarRect_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {R : ℝ} (hR : 0 ≤ R) (hf : IntegrableOn f (polarRect 0)) :
    ∫ p in polarRect 0, f p = (∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, f p) +
      ∫ p in polarRect R, f p := by
  have hU : polarRect 0 = Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi ∪ polarRect R := by
    unfold polarRect; rw [← Set.union_prod, Ioc_union_Ioi_eq_Ioi hR]
  have hd : Disjoint (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) (polarRect R) := by
    unfold polarRect
    exact Set.disjoint_prod.2 (Or.inl (Set.Ioc_disjoint_Ioi le_rfl))
  rw [hU] at hf ⊢
  exact setIntegral_union hd (measurableSet_polarRect R) (hf.mono_set subset_union_left)
    (hf.mono_set subset_union_right)

theorem norm_setIntegral_inner_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {R C : ℝ} (hR : 0 ≤ R)
    (hC : ∀ p ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, ‖f p‖ ≤ C) :
    ‖∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, f p‖ ≤ C * (R * (2 * Real.pi)) := by
  have hfin : volume (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin hC
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by
      linarith [Real.pi_pos])]
  ring


/-- The `L¹` norm of `g` in polar coordinates about `z`: `∫ ‖g‖ = ∫_0^∞ r n(r) dr`. -/
theorem integral_norm_eq_polar {g : Plane → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : Plane) :
    IntegrableOn (fun r : ℝ => r * ∫ θ in Ioo (-Real.pi) Real.pi, ‖g (polarPt z r θ)‖) (Ioi 0) ∧
      ∫ x, ‖g x‖ = ∫ r in Ioi 0, r * ∫ θ in Ioo (-Real.pi) Real.pi, ‖g (polarPt z r θ)‖ := by
  obtain ⟨ρ₀, -, hρ⟩ := exists_radius hc z
  have hF : IntegrableOn (fun p : ℝ × ℝ => p.1 • ‖g (polarPt z p.1 p.2)‖) (polarRect 0) :=
    integrableOn_polarRect (ρ₀ := ρ₀)
      (continuous_fst.smul (continuous_polar hg z).norm)
      (fun p (hp : ρ₀ < p.1) => by simp [(hρ p.1 p.2 hp).1]) 0
  constructor
  · have h := hF
    unfold polarRect at h
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    have := h.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp [integral_const_mul]
  · rw [integral_eq_polar (fun x => ‖g x‖) z, polarCoord_target, setIntegral_polarRect 0 hF]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp [integral_const_mul]

/-- The bound on the part of the singular integral outside the disk of radius `R`. -/
theorem norm_Yout_le {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) {R : ℝ} (hR : 0 < R) :
    ‖∫ p in polarRect R, wt 2 p.2 * angD g z p.1 p.2‖ ≤ 2 / R ^ 2 * ∫ x, ‖g x‖ := by
  obtain ⟨hint, hI⟩ := integral_norm_eq_polar hg.continuous hc z
  set n : ℝ → ℝ := fun r => ∫ θ in Ioo (-Real.pi) Real.pi, ‖g (polarPt z r θ)‖ with hn
  have hn0 : ∀ r, 0 ≤ n r := fun r => integral_nonneg fun _ => norm_nonneg _
  rw [integral_polarRect_wt_angD hg hc z 2 hR.le]
  calc ‖∫ r in Ioi R, -(((2 : ℤ) : ℂ) * Complex.I / r) *
          ∫ θ in Ioo (-Real.pi) Real.pi, wt 2 θ * g (polarPt z r θ)‖
      ≤ ∫ r in Ioi R, ‖-(((2 : ℤ) : ℂ) * Complex.I / r) *
          ∫ θ in Ioo (-Real.pi) Real.pi, wt 2 θ * g (polarPt z r θ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi R, 2 / R ^ 2 * (r * n r) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((hint.mono_set (Ioi_subset_Ioi hR.le)).const_mul _) ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun r hr => ?_
        have hr' : R < r := hr
        have hrpos : 0 < r := hR.trans hr'
        have h1 : ‖∫ θ in Ioo (-Real.pi) Real.pi, wt 2 θ * g (polarPt z r θ)‖ ≤ n r := by
          refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
          simp [hn, norm_wt]
        have h2 : ‖-(((2 : ℤ) : ℂ) * Complex.I / r)‖ = 2 / r := by
          simp [abs_of_pos hrpos]
        rw [norm_mul, h2]
        calc 2 / r * ‖∫ θ in Ioo (-Real.pi) Real.pi, wt 2 θ * g (polarPt z r θ)‖
            ≤ 2 / r * n r := by gcongr
          _ ≤ 2 / R ^ 2 * (r * n r) := by
            have : 2 / r ≤ 2 / R ^ 2 * r := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hrpos (by positivity)]
              nlinarith
            calc 2 / r * n r ≤ (2 / R ^ 2 * r) * n r := mul_le_mul_of_nonneg_right this (hn0 r)
              _ = 2 / R ^ 2 * (r * n r) := by ring
    _ = 2 / R ^ 2 * ∫ r in Ioi R, r * n r := integral_const_mul _ _
    _ ≤ 2 / R ^ 2 * ∫ r in Ioi 0, r * n r := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
          (Filter.Eventually.of_forall (Ioi_subset_Ioi hR.le))) (by positivity)
        exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => mul_nonneg (le_of_lt hr) (hn0 r)
    _ = 2 / R ^ 2 * ∫ x, ‖g x‖ := by rw [hI]


/-- The bound on `T g (z)` with a free radius `R`: the disk of radius `R` contributes at most
`2γR`, and the rest at most `s + ‖g‖₁ / (π R²)`. -/
theorem norm_beurling_le_aux {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {γ s : ℝ} (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (hs : ∀ x, ‖g x‖ ≤ s) (z : Plane) {R : ℝ}
    (hR : 0 < R) :
    ‖beurling g z‖ ≤ 2 * γ * R + s + (∫ x, ‖g x‖) / (Real.pi * R ^ 2) := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ 0)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs 0)
  have hdef : beurling g z = -(1 / (2 * Real.pi) : ℂ) *
      ((∫ p in polarRect 0, wt 2 p.2 * radD g z p.1 p.2) +
        Complex.I * ∫ p in polarRect 0, wt 2 p.2 * angD g z p.1 p.2) :=
    integral_polar_weighted hg hc z 2 (fun ζ => conjCauchyKernel (z - ζ) * dbar g ζ)
      (fun r θ hr => polar_conj_cauchy_integrand g z hr θ)
  have hXs := setIntegral_polarRect_split hR.le (integrableOn_polarRect_wt_radD hg hc z 2 0)
  have hYs := setIntegral_polarRect_split hR.le (integrableOn_polarRect_wt_angD hg hc z 2 0)
  have hXin := norm_setIntegral_inner_le (f := fun p : ℝ × ℝ => wt 2 p.2 * radD g z p.1 p.2)
    (C := γ) hR.le (fun p _ => by
      rw [norm_mul, norm_wt, one_mul]; exact norm_radD_le z hγ _ _)
  have hYin := norm_setIntegral_inner_le (f := fun p : ℝ × ℝ => wt 2 p.2 * angD g z p.1 p.2)
    (C := γ) hR.le (fun p _ => by
      rw [norm_mul, norm_wt, one_mul]; exact norm_angD_le z hγ _ _)
  have hXout : ‖∫ p in polarRect R, wt 2 p.2 * radD g z p.1 p.2‖ ≤ s * (2 * Real.pi) := by
    rw [integral_polarRect_wt_radD hg hc z 2 R, norm_neg]
    have hfin : volume (Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin
      (f := fun θ => wt 2 θ * g (polarPt z R θ)) (C := s)
      (fun θ _ => by rw [norm_mul, norm_wt, one_mul]; exact hs _)
    refine h.trans (le_of_eq ?_)
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hYout := norm_Yout_le hg hc z hR
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : ‖-(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    simp [abs_of_pos hpi]
  rw [hdef, norm_mul, hnorm, hXs, hYs]
  set I₁ : ℝ := ∫ x, ‖g x‖
  have h1 : ‖((∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, wt 2 p.2 * radD g z p.1 p.2) +
      (∫ p in polarRect R, wt 2 p.2 * radD g z p.1 p.2)) +
      Complex.I * ((∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, wt 2 p.2 * angD g z p.1 p.2) +
        ∫ p in polarRect R, wt 2 p.2 * angD g z p.1 p.2)‖ ≤
      γ * (R * (2 * Real.pi)) + s * (2 * Real.pi) + (γ * (R * (2 * Real.pi)) + 2 / R ^ 2 * I₁) := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add hXin hXout)) ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans (add_le_add hYin hYout)
  calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * (γ * (R * (2 * Real.pi)) + s * (2 * Real.pi) +
        (γ * (R * (2 * Real.pi)) + 2 / R ^ 2 * I₁)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * γ * R + s + I₁ / (Real.pi * R ^ 2) := by
        field_simp
        ring


theorem final_arith {γ I a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : γ = a ^ 3) (hI : I = b ^ 3) :
    2 * γ * (b / a) + 3 / 2 * a ^ 2 * b + I / (Real.pi * (b / a) ^ 2) ≤ 10 * a ^ 2 * b := by
  subst hγ hI
  have h1 : b ^ 3 / (Real.pi * (b / a) ^ 2) = a ^ 2 * b / Real.pi := by
    field_simp
  have h2 : a ^ 2 * b / Real.pi ≤ a ^ 2 * b :=
    div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have h3 : 2 * a ^ 3 * (b / a) = 2 * a ^ 2 * b := by field_simp
  rw [h1, h3]
  nlinarith [mul_pos (pow_pos ha 2) hb]

/-- Lemma 6(ii), with the constant `10` in place of `5`. -/
theorem norm_beurling_le {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) {γ : ℝ}
    (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (z : Plane) :
    ‖beurling g z‖ ≤ 10 * γ ^ (2/3 : ℝ) * (∫ x, ‖g x‖) ^ (1/3 : ℝ) := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ 0)
  have hI0 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  set I : ℝ := ∫ x, ‖g x‖ with hI
  have hlip : LipschitzWith (Real.toNNReal γ) g :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hg.differentiable one_ne_zero) (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hγ0]; exact hγ x)
  have hsup : ∀ x, ‖g x‖ ≤ 3 / 2 * γ ^ (2/3 : ℝ) * I ^ (1/3 : ℝ) := fun x => by
    have := norm_le_interp hlip hc x
    rwa [Real.coe_toNNReal _ hγ0] at this
  have hrhs : 0 ≤ 10 * γ ^ (2/3 : ℝ) * I ^ (1/3 : ℝ) := by positivity
  by_cases hdeg : γ = 0 ∨ I = 0
  · have hg0 : g = fun _ => 0 := by
      funext x
      have := hsup x
      have h0 : 3 / 2 * γ ^ (2/3 : ℝ) * I ^ (1/3 : ℝ) = 0 := by
        rcases hdeg with h | h <;> simp [h]
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have : beurling g z = 0 := by
      simp [beurling, dbar, hg0]
    rw [this, norm_zero]; exact hrhs
  · push Not at hdeg
    have hγp : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hdeg.1)
    have hIp : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hdeg.2)
    set a : ℝ := γ ^ (1/3 : ℝ) with ha
    set b : ℝ := I ^ (1/3 : ℝ) with hb
    have hapos : 0 < a := Real.rpow_pos_of_pos hγp _
    have hbpos : 0 < b := Real.rpow_pos_of_pos hIp _
    have ha3 : γ = a ^ 3 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hγ0]; norm_num
    have hb3 : I = b ^ 3 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hI0]; norm_num
    have ha2 : γ ^ (2/3 : ℝ) = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hγ0]; norm_num
    rw [ha2] at hsup ⊢
    have := norm_beurling_le_aux hg hc hγ hsup z (div_pos hbpos hapos)
    refine this.trans ?_
    rw [← hI]
    have h := final_arith hapos hbpos ha3 hb3
    linarith

end Bressan.DoubleLog
