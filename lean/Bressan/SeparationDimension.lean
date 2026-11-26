import Bressan.SeparationTheorem
import Bressan.SeparationDimensionFlow

/-! # Bressan's Conjecture 2 in every dimension

End of Section 3 of the paper on Conjecture 2. Write a point of `ℝ^(k+2)` as `(z, w)` with `z ∈ ℝ²`
and `w ∈ ℝ^k`. The products of `X` and `Y` with the unit cube `[0,1]^k` have measure one, the
translation by `(0, ε)` in the second coordinate matches them, and the velocity field
`(θ(w) f(t,z), 0)`, where `θ` is a smooth compactly supported function equal to one on the cube, is
divergence-free and moves the points of the products as `f` moves their first two coordinates. Its
total variation is at most a constant depending on `k` times the total variation of `f` plus
`∫₀¹ ∫ |f|`, which is bounded because `f` is bounded and supported in a fixed box. When `X` is
compact, so are the products. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace Bressan.Separation

/-- The first two coordinates of a point of `ℝ^(k+2)`. -/
def planePart {k : ℕ} (x : Space (k+2)) : Plane := WithLp.toLp 2 ![x 0, x 1]

/-- The last `k` coordinates of a point of `ℝ^(k+2)`. -/
def restPart {k : ℕ} (x : Space (k+2)) : Space k := WithLp.toLp 2 (fun i => x (i.addNat 2))

/-- The unit cube `[0,1]^k`. -/
def cube (k : ℕ) : Set (Space k) := {w | ∀ i, w i ∈ Icc (0:ℝ) 1}

theorem cube_eq (k : ℕ) : cube k = WithLp.ofLp ⁻¹' Icc (0 : Fin k → ℝ) 1 := by
  ext w
  simp [cube, Pi.le_def, forall_and]

theorem measurableSet_cube (k : ℕ) : MeasurableSet (cube k) := by
  rw [cube_eq]
  exact (PiLp.volume_preserving_ofLp (Fin k)).measurable measurableSet_Icc

/-- The unit cube has volume one. -/
theorem volume_cube (k : ℕ) : volume (cube k) = 1 := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- The product of a measurable set of the plane with the unit cube has the area of the set. -/
theorem volume_product {k : ℕ} {A : Set Plane} (hA : MeasurableSet A) :
    volume {x : Space (k+2) | planePart x ∈ A ∧ restPart x ∈ cube k} = volume A := by
  have : {x : Space (k+2) | planePart x ∈ A ∧ restPart x ∈ cube k} =
      Dimension.split k ⁻¹' (A ×ˢ cube k) := rfl
  rw [this, (Dimension.measurePreserving_split k).measure_preimage
    (hA.prod (measurableSet_cube k)).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    volume_cube, mul_one]

theorem cube_subset_closedBall (k : ℕ) : cube k ⊆ Metric.closedBall 0 (k + 1) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin k, (1:ℝ)) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [(hw i).1, (hw i).2])
    _ ≤ Real.sqrt (((k:ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by simp; nlinarith)
    _ = k + 1 := Real.sqrt_sq (by positivity)

/-- The unit cube is compact. -/
theorem isCompact_cube (k : ℕ) : IsCompact (cube k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (Metric.isBounded_closedBall.subset (cube_subset_closedBall k))
  have : cube k = ⋂ i, (fun w : Space k => w i) ⁻¹' Icc 0 1 := by
    ext w
    simp [cube]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

/-- The flow of `(θ(w) f(t,z), 0)` for a divergence-free field `f` on the plane, bounded by `M` and
supported in the box `[-R,R]²`. -/
theorem product_flow (k : ℕ) : ∃ C > (0:ℝ), ∀ (F : PlaneFlow) (R M : ℝ),
    (∀ t p, p ∉ box R → F.velocity t p = 0) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F.velocity t) p = 0) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖F.velocity t p‖ ≤ M) →
    ∃ f Ψ : ℝ → Space (k+2) → Space (k+2), ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ x, Ψ 0 x = x) ∧
      (∀ x, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Ψ s x) (f t (Ψ t x)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ Ω : Set (Space (k+2)), MeasurableSet Ω →
        volume (Ψ t '' Ω) = volume Ω) ∧
      (∀ x, restPart x ∈ cube k → planePart (Ψ 1 x) = F.trajectory 1 (planePart x)) ∧
      totalVariation 1 f ≤
        ENNReal.ofReal C * (totalVariation 1 F.velocity + ENNReal.ofReal (M * (2 * R) ^ 2)) := by
  obtain ⟨A, B, hA, hB, hint⟩ := Dimension.lintegral_productField_le k
  set θ : Space k → ℝ := ⇑(Dimension.bump k) with hθ_def
  have hθs : ContDiff ℝ ∞ θ := (Dimension.bump k).contDiff
  set α := ENNReal.ofReal A * ∫⁻ w, ENNReal.ofReal (θ w) with hα_def
  set β := ENNReal.ofReal B * ∫⁻ w, ENNReal.ofReal ‖fderiv ℝ θ w‖ with hβ_def
  have hα : α ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Dimension.lintegral_bump_lt_top k).ne
  have hβ : β ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Dimension.lintegral_fderiv_bump_lt_top k).ne
  set C := α.toReal + β.toReal + 1 with hC_def
  have hαC : α ≤ ENNReal.ofReal C := by
    rw [ENNReal.le_ofReal_iff_toReal_le hα (by positivity)]
    linarith [ENNReal.toReal_nonneg (a := β)]
  have hβC : β ≤ ENNReal.ofReal C := by
    rw [ENNReal.le_ofReal_iff_toReal_le hβ (by positivity)]
    linarith [ENNReal.toReal_nonneg (a := α)]
  refine ⟨C, by positivity, ?_⟩
  intro F R M hR hdiv hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩ 0)
  have hBL : ∀ c : ℝ, BoundedLipschitz (fun t p => c • F.velocity t p) := fun c =>
    boundedLipschitz_of_support (R := R)
      (show ContDiff ℝ ∞ (fun q : ℝ × Plane => c • F.velocity q.1 q.2) from F.smooth.const_smul c)
      (fun t p hp => by simp [hR t p hp])
  choose Φ hΦ using fun c => flow_exists (hBL c)
  refine ⟨Dimension.productField k F.velocity θ, Dimension.productFlow k Φ θ,
    Dimension.contDiff_productField F.smooth hθs, Dimension.productFlow_zero hΦ θ,
    fun x t ht => Dimension.productFlow_solves hΦ θ x ht,
    fun t ht Ω hΩ => Dimension.volume_image_productFlow F.smooth hR hdiv hΦ hθs.continuous ht hΩ,
    ?_, ?_⟩
  · intro x hx
    have h1 : θ (restPart x) = 1 := (Dimension.bump k).one_of_mem_closedBall
      (cube_subset_closedBall k hx)
    have e : planePart (Dimension.productFlow k Φ θ 1 x) = Φ 1 1 (planePart x) := by
      have := Dimension.split_productFlow (Φ := Φ) θ 1 x
      change (Dimension.split k _).1 = _
      rw [this]
      change Φ (θ (restPart x)) 1 (planePart x) = _
      rw [h1]
    rw [e]
    refine curve_unique (γ := fun s => Φ 1 s (planePart x))
      (δ := fun s => F.trajectory s (planePart x)) (boundedLipschitz_of_support F.smooth hR)
      (fun t ht => ?_) (fun t ht => F.solves _ t ht) ?_ 1 ⟨zero_le_one, le_rfl⟩
    · simpa using (hΦ 1).2 (planePart x) t ht
    · simp [(hΦ 1).1, F.initial]
  · unfold totalVariation
    set X : ℝ → ℝ≥0∞ := fun t => ∫⁻ z, ENNReal.ofReal (frobenius (fderiv ℝ (F.velocity t) z))
      with hX
    set K₀ := ENNReal.ofReal (M * (2 * R) ^ 2)
    calc ∫⁻ t in Icc 0 1, ∫⁻ x,
          ENNReal.ofReal (frobenius (fderiv ℝ (Dimension.productField k F.velocity θ t) x))
        ≤ ∫⁻ t in Icc 0 1, (α * X t + β * K₀) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          refine (hint F.velocity θ F.smooth hθs (fun w => (Dimension.bump k).nonneg) t).trans ?_
          have hY := Dimension.lintegral_norm_le hR (fun p => hM t ht p) hM0
          calc _ ≤ ENNReal.ofReal A * X t * (∫⁻ w, ENNReal.ofReal (θ w)) +
                ENNReal.ofReal B * K₀ * (∫⁻ w, ENNReal.ofReal ‖fderiv ℝ θ w‖) := by
                gcongr
            _ = _ := by rw [hα_def, hβ_def]; ring
      _ = α * (∫⁻ t in Icc 0 1, X t) + β * K₀ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hα,
            setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal C * (∫⁻ t in Icc 0 1, X t) + ENNReal.ofReal C * K₀ := by
          gcongr
      _ = _ := (mul_add _ _ _).symm

theorem planePart_add_single {k : ℕ} (x : Space (k+2)) (ε : ℝ) :
    planePart (x + EuclideanSpace.single 1 ε) = planePart x + EuclideanSpace.single 1 ε := by
  ext i
  fin_cases i <;> simp [planePart]

theorem restPart_add_single {k : ℕ} (x : Space (k+2)) (ε : ℝ) :
    restPart (x + EuclideanSpace.single 1 ε) = restPart x := by
  ext i
  simp only [restPart, PiLp.add_apply, PiLp.single_apply]
  have : i.addNat 2 ≠ (1 : Fin (k+2)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [this]

/-- The conclusion of Bressan's Conjecture 2 fails for compact sets in every dimension `m ≥ 2`
with `κ' = 1`, for every constant `c > 0` at arbitrarily small `ε`. -/
theorem compact_separation_bound_fails :
    ∀ m : ℕ, 2 ≤ m → ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀,
      ¬ CompactSeparationBound m 1 c ε := by
  intro m hm c hc ε₀ hε₀
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨C, hC, R, hR, ε₁, hε₁, H⟩ := compact_separation_theorem
  obtain ⟨Ck, hCk, prod⟩ := product_flow k
  set A := Ck * C * (2 * R) ^ 2 with hA
  have Apos : 0 ≤ A := by positivity
  have lim1 : Tendsto (fun ε : ℝ => Real.log (Real.log (1/ε))) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp
        (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop))
  have lim2 : Tendsto (fun ε : ℝ => Real.log (1/ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)
  have m0 : (0:ℝ) < min (min ε₀ ε₁) (1/3) := by positivity
  obtain ⟨ε, ⟨hbig, hlarge⟩, hεpos, hεlt⟩ :=
    (((lim1.eventually_gt_atTop (2 * Ck * C / c)).and (lim2.eventually_gt_atTop (2 * A / c))).and
      (Ioo_mem_nhdsGT m0)).exists
  have hε0 : ε < ε₀ := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε < ε₁ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε < 1/3 := hεlt.trans_le (min_le_right _ _)
  refine ⟨ε, ⟨hεpos, hε0⟩, fun hb => ?_⟩
  obtain ⟨X, F, Xcpt, Xvol, Fdiv, Fsupp, Fdown, Fup, Fspeed, Fcost⟩ := H ε ⟨hεpos, hε1⟩
  obtain ⟨f, Ψ, fsmooth, Ψ0, Ψsolves, Ψarea, Ψplane, fcost⟩ := prod F R C Fsupp Fdiv Fspeed
  set v : Space (k+2) := EuclideanSpace.single 1 ε with hv
  set X' := {x : Space (k+2) | planePart x ∈ X ∧ restPart x ∈ cube k} with hX'
  have X'vol : volume X' = 1 := by rw [hX', volume_product Xcpt.isClosed.measurableSet, Xvol]
  have X'cpt : IsCompact X' := by
    have : X' = (Dimension.split k).toHomeomorph ⁻¹' (X ×ˢ cube k) := rfl
    rw [this]
    exact (Dimension.split k).toHomeomorph.isCompact_preimage.mpr (Xcpt.prod (isCompact_cube k))
  have key := hb X' ((· + v) '' X') (· + v) 1 f Ψ X'cpt (X'cpt.image (continuous_add_const v))
    X'vol
    (by rw [Set.image_add_right, measure_preimage_add_right, X'vol])
    (Set.mapsTo_image _ _)
    ((measurePreserving_add_right volume v).restrict_image_emb
      (MeasurableEquiv.addRight v).measurableEmbedding X')
    (fun x _ => by simp [hv, abs_of_pos hεpos])
    one_pos fsmooth.contDiffOn Ψ0 Ψsolves
    (fun t ht Ω hΩ => by rw [Ψarea t ht Ω hΩ]; simp)
    (by
      rintro x ⟨hxX, hxc⟩ _ ⟨y, ⟨hyX, hyc⟩, rfl⟩
      have h1 := Fdown _ hxX
      have h2 := Fup _ hyX
      rw [← Ψplane x hxc] at h1
      rw [← planePart_add_single, ← Ψplane (y + v) (by rw [hv, restPart_add_single]; exact hyc)]
        at h2
      have h3 := PiLp.norm_apply_le (Ψ 1 x - Ψ 1 (y + v)) 1
      simp only [planePart, PiLp.sub_apply, Real.norm_eq_abs] at h1 h2 h3
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
      have : 1 ≤ |Ψ 1 x 1 - Ψ 1 (y + v) 1| := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      exact this.trans h3)
  have hL : 1 < Real.log (1/ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [lt_div_iff₀ hεpos]; nlinarith
  have hlog : |Real.log ε| = Real.log (1/ε) := by
    rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hεpos (by linarith))]
  have hloglog : 0 < Real.log (Real.log (1/ε)) := lt_of_le_of_lt (by positivity) hbig
  have hq : 0 ≤ C * Real.log (1/ε) / Real.log (Real.log (1/ε)) := by positivity
  have bound := key.trans (fcost.trans (mul_le_mul_right (add_le_add Fcost le_rfl) _))
  rw [← ENNReal.ofReal_add hq (by positivity), ← ENNReal.ofReal_mul hCk.le, hlog,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at bound
  have e1 : Ck * (C * Real.log (1/ε) / Real.log (Real.log (1/ε))) ≤ c * Real.log (1/ε) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hloglog (by norm_num)]
    have := (div_lt_iff₀ hc).mp hbig
    nlinarith
  have e2 : Ck * (C * (2 * R) ^ 2) < c * Real.log (1/ε) / 2 := by
    have := (div_lt_iff₀ hc).mp hlarge
    rw [hA] at this
    nlinarith
  nlinarith

/-- The inequality of Conjecture 2 for all sets implies the inequality for compact sets. -/
theorem SeparationBound.compact {m : ℕ} {κ' c ε : ℝ} (h : SeparationBound m κ' c ε) :
    CompactSeparationBound m κ' c ε :=
  fun X Y φ T f Ψ _ _ => h X Y φ T f Ψ

/-- The conclusion of Bressan's Conjecture 2 fails in every dimension `m ≥ 2` with `κ' = 1` for
every constant `c > 0` at arbitrarily small `ε`. -/
theorem separation_bound_fails_dimension :
    ∀ m : ℕ, 2 ≤ m → ∀ c > (0:ℝ), ∀ ε₀ > (0:ℝ), ∃ ε ∈ Ioo 0 ε₀, ¬ SeparationBound m 1 c ε := by
  intro m hm c hc ε₀ hε₀
  obtain ⟨ε, hε, h⟩ := compact_separation_bound_fails m hm c hc ε₀ hε₀
  exact ⟨ε, hε, fun hb => h hb.compact⟩

end Bressan.Separation
