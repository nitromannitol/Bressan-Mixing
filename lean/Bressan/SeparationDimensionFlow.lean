import Bressan.PlaneODE

/-! # Products of planar flows with a cube

Auxiliary results for the end of Section 3 of the paper on Conjecture 2. The space `ℝ^(k+2)` is
identified with `ℝ² × ℝ^k` by a linear equivalence that preserves volume. For a smooth field `f`
on the plane supported in a box and a smooth function `θ` on `ℝ^k`, the flow of
`(θ(w) f(t,z), 0)` acts on the slice `w = const` by the flow of `θ(w) f`. Its maps are continuous
and injective (Grönwall's inequality, uniqueness of solution curves), so they carry Borel sets to
Borel sets, and they preserve volume by Fubini's theorem. The total variation of the field is
bounded by Tonelli's theorem. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal NNReal Topology
namespace Bressan.Separation.Dimension

/-- The splitting of a point of `ℝ^(k+2)` into its first two and its last `k` coordinates. -/
def splitLinear (k : ℕ) : Space (k+2) ≃ₗ[ℝ] Plane × Space k where
  toFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 (fun i => x (i.addNat 2)))
  invFun p := WithLp.toLp 2
    (fun i : Fin (k+2) => if h : (i : ℕ) < 2 then p.1 ⟨i, h⟩ else p.2 ⟨i - 2, by omega⟩)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i; simp
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i; simp
  left_inv x := by
    ext ⟨i, hi⟩
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with h
    · interval_cases i <;> rfl
    · exact congrArg x.ofLp (Fin.ext (by simp; omega))
  right_inv p := by
    rcases p with ⟨z, w⟩
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i
      simp

/-- The splitting as a continuous linear equivalence. -/
def split (k : ℕ) : Space (k+2) ≃L[ℝ] Plane × Space k :=
  (splitLinear k).toContinuousLinearEquiv

theorem split_apply_fst {k : ℕ} (x : Space (k+2)) :
    (split k x).1 = WithLp.toLp 2 ![x 0, x 1] := rfl

theorem split_apply_snd {k : ℕ} (x : Space (k+2)) :
    (split k x).2 = WithLp.toLp 2 (fun i => x (i.addNat 2)) := rfl

/-- The splitting preserves volume. -/
theorem measurePreserving_split (k : ℕ) : MeasurePreserving (split k) := by
  let σ : Fin 2 ⊕ Fin k ≃ Fin (k+2) := finSumFinEquiv.trans (finCongr (by omega))
  have h := ((PiLp.volume_preserving_toLp (Fin 2)).prod
    (PiLp.volume_preserving_toLp (Fin k))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin k => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (k+2) => ℝ) σ).symm.comp
    (PiLp.volume_preserving_ofLp (Fin (k+2)))))
  have e : ⇑(split k) = Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin k => ℝ) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (k+2) => ℝ) σ).symm ∘ WithLp.ofLp := by
    have hs : ∀ (y : Fin (k+2) → ℝ) a,
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm y a = y (σ a) :=
      fun y a => Equiv.piCongrLeft_symm_apply (fun _ => ℝ) σ y a
    funext x
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [split_apply_fst, MeasurableEquiv.coe_sumPiEquivProdPi, σ] <;> rfl
    · ext i
      simp only [split_apply_snd, Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
        Prod.map, Equiv.sumPiEquivProdPi_apply, PiLp.toLp_apply, hs]
      exact congrArg x.ofLp (Fin.ext (by simp [σ]))
  rw [e]
  exact h

/-! ### Flows of the planar field scaled by a constant -/

/-- The bound of Grönwall's inequality depends continuously on the initial distance and the
error. -/
theorem continuous_gronwallBound (K x : ℝ) :
    Continuous (fun q : ℝ × ℝ => gronwallBound q.1 K q.2 x) := by
  unfold gronwallBound
  split_ifs <;> fun_prop

theorem hasDerivWithinAt_Ici {γ : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivWithinAt γ v (Icc 0 1) t) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt γ v (Ici t) t :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) (fun _ hs => ⟨ht.1.trans hs.1, hs.2.le⟩))

variable {F : ℝ → Plane → Plane} {Φ : ℝ → ℝ → Plane → Plane}

/-- The time-`t` map of the flow of `c f` depends continuously on the point and on `c`. -/
theorem continuous_scaledFlow (hF : BoundedLipschitz F)
    (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (fun q : Plane × ℝ => Φ q.2 t q.1) := by
  obtain ⟨M, hM⟩ := hF.bounded
  obtain ⟨K, hK⟩ := hF.lipschitz
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, c₀⟩
  have cont : ∀ c z, ContinuousOn (fun s => Φ c s z) (Icc 0 1) :=
    fun c z s hs => ((hΦ c).2 z s hs).continuousWithinAt
  have key : ∀ q : Plane × ℝ, dist (Φ q.2 t q.1) (Φ c₀ t z₀) ≤
      gronwallBound (dist q.1 z₀) (‖c₀‖₊ * K) (|q.2 - c₀| * M) t := by
    rintro ⟨z, c⟩
    have := dist_le_of_approx_trajectories_ODE_of_mem (v := fun t p => c₀ • F t p)
      (s := fun _ => univ) (K := ‖c₀‖₊ * K) (f := fun s => Φ c s z) (g := fun s => Φ c₀ s z₀)
      (f' := fun s => c • F s (Φ c s z)) (g' := fun s => c₀ • F s (Φ c₀ s z₀))
      (a := 0) (b := 1) (εf := |c - c₀| * M) (εg := 0) (δ := dist z z₀)
      (fun s hs => ((lipschitzWith_smul c₀).comp (hK s (Ico_subset_Icc_self hs))).lipschitzOnWith)
      (cont c z) (fun s hs => hasDerivWithinAt_Ici ((hΦ c).2 z s (Ico_subset_Icc_self hs)) hs)
      (fun s hs => by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM s (Ico_subset_Icc_self hs) _) (abs_nonneg _))
      (fun _ _ => trivial)
      (cont c₀ z₀) (fun s hs => hasDerivWithinAt_Ici ((hΦ c₀).2 z₀ s (Ico_subset_Icc_self hs)) hs)
      (fun _ _ => by simp) (fun _ _ => trivial) (by simp [(hΦ c).1 z, (hΦ c₀).1 z₀]) t ht
    simpa using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) key ?_
  have hc : Continuous (fun q : Plane × ℝ =>
      gronwallBound (dist q.1 z₀) (‖c₀‖₊ * K) (|q.2 - c₀| * M) t) :=
    (continuous_gronwallBound _ _).comp ((continuous_fst.dist continuous_const).prodMk
      ((continuous_snd.sub continuous_const).abs.mul continuous_const))
  simpa [gronwallBound_ε0_δ0] using hc.tendsto (z₀, c₀)

/-- The time-`t` map of the flow of `c f` is injective for `0 ≤ t ≤ 1`. -/
theorem injective_scaledFlow (hFs : ContDiff ℝ ∞ (Function.uncurry F)) {R : ℝ}
    (hR : ∀ t p, p ∉ box R → F t p = 0) (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c))
    (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Function.Injective (Φ c t) := by
  intro z z' h
  let v : ℝ → Plane → Plane := fun s p => (-(t * c)) • F (t * (1 - s)) p
  have hv : BoundedLipschitz v := by
    refine boundedLipschitz_of_support (R := R) ?_ (fun s p hp => by simp [v, hR _ p hp])
    show ContDiff ℝ ∞ (fun q : ℝ × Plane => (-(t * c)) • F (t * (1 - q.1)) q.2)
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × Plane => (t * (1 - q.1), q.2)) := by fun_prop
    exact (hFs.comp h1).const_smul (-(t * c))
  have σmaps : MapsTo (fun s : ℝ => t * (1 - s)) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg ht.1 (by linarith [hs.2]), by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have back : ∀ y, ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Φ c (t * (1 - s)) y)
      (v s (Φ c (t * (1 - s)) y)) (Icc 0 1) s := by
    intro y s hs
    have hσ : HasDerivWithinAt (fun s : ℝ => t * (1 - s)) (-t) (Icc 0 1) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).const_mul t).hasDerivWithinAt
    have := ((hΦ c).2 y _ (σmaps hs)).scomp s hσ σmaps
    have e : v s (Φ c (t * (1 - s)) y) = -t • (c • F (t * (1 - s)) (Φ c (t * (1 - s)) y)) := by
      simp only [v, smul_smul]
      congr 1
      ring
    rw [e]
    exact this
  have := curve_unique hv (back z) (back z') (by simpa using h) 1 ⟨zero_le_one, le_rfl⟩
  simpa [(hΦ c).1] using this

theorem divergence_const_smul {g : Plane → Plane} (hg : Differentiable ℝ g) (c : ℝ) (p : Plane) :
    divergence (fun q => c • g q) p = c * divergence g p := by
  simp [divergence, fderiv_fun_const_smul (hg p)]

/-- The time-`t` map of the flow of `c f` preserves area when `f` is divergence-free. -/
theorem area_scaledFlow (hFs : ContDiff ℝ ∞ (Function.uncurry F)) {R : ℝ}
    (hR : ∀ t p, p ∉ box R → F t p = 0) (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F t) p = 0)
    (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c)) (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {Ω : Set Plane} (hΩ : MeasurableSet Ω) : volume (Φ c t '' Ω) = volume Ω := by
  have hv : BoundedLipschitz (fun t p => c • F t p) :=
    boundedLipschitz_of_support (R := R)
      (show ContDiff ℝ ∞ (fun q : ℝ × Plane => c • F q.1 q.2) from hFs.const_smul c)
      (fun s p hp => by simp [hR _ p hp])
  refine flow_area hv (fun s hs p => ?_) (hΦ c) t ht Ω hΩ
  have hd : Differentiable ℝ (F s) := (hFs.comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (s,p)))).differentiable
    (by simp)
  rw [divergence_const_smul hd, hdiv s hs p, mul_zero]

/-- The map `(z, w) ↦ (Φ_t^{θ(w)}(z), w)` of `ℝ² × ℝ^k` preserves volume, where `Φ^c` is the
flow of `c f`. -/
theorem volume_image_product {k : ℕ} (hFs : ContDiff ℝ ∞ (Function.uncurry F)) {R : ℝ}
    (hR : ∀ t p, p ∉ box R → F t p = 0) (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F t) p = 0)
    (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c)) {θ : Space k → ℝ} (hθ : Continuous θ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {S : Set (Plane × Space k)} (hS : MeasurableSet S) :
    volume ((fun y : Plane × Space k => (Φ (θ y.2) t y.1, y.2)) '' S) = volume S := by
  set T := fun y : Plane × Space k => (Φ (θ y.2) t y.1, y.2) with hT_def
  have hF : BoundedLipschitz F := boundedLipschitz_of_support hFs hR
  have hT : Continuous T :=
    ((continuous_scaledFlow hF hΦ ht).comp (continuous_fst.prodMk (hθ.comp continuous_snd))).prodMk
      continuous_snd
  have hTinj : Function.Injective T := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    simp only [T, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [injective_scaledFlow hFs hR hΦ _ ht h1]
  have hTS : MeasurableSet (T '' S) := hS.image_of_continuousOn_injOn hT.continuousOn hTinj.injOn
  have slice : ∀ w, (fun z => (z, w)) ⁻¹' (T '' S) = Φ (θ w) t '' ((fun z => (z, w)) ⁻¹' S) := by
    intro w
    ext z
    simp only [mem_preimage, mem_image, T, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨z', w', h, h1, rfl⟩
      exact ⟨z', h, h1⟩
    · rintro ⟨z', h, h1⟩
      exact ⟨z', w, h, h1, rfl⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTS, Measure.prod_apply_symm hS]
  refine lintegral_congr fun w => ?_
  rw [slice, area_scaledFlow hFs hR hdiv hΦ _ ht (measurable_prodMk_right hS)]

/-! ### The flow and the velocity field on `ℝ^(k+2)` -/

/-- The map `x ↦ (Φ_t^{θ(w)}(z), w)` for `x = (z, w)`. -/
def productFlow (k : ℕ) (Φ : ℝ → ℝ → Plane → Plane) (θ : Space k → ℝ) (t : ℝ)
    (x : Space (k+2)) : Space (k+2) :=
  (split k).symm (Φ (θ (split k x).2) t (split k x).1, (split k x).2)

/-- The velocity field `(θ(w) f(t,z), 0)`. -/
def productField (k : ℕ) (F : ℝ → Plane → Plane) (θ : Space k → ℝ) (t : ℝ)
    (x : Space (k+2)) : Space (k+2) :=
  (split k).symm (θ (split k x).2 • F t (split k x).1, 0)

theorem split_productFlow {k : ℕ} (θ : Space k → ℝ) (t : ℝ) (x : Space (k+2)) :
    split k (productFlow k Φ θ t x) = (Φ (θ (split k x).2) t (split k x).1, (split k x).2) := by
  simp [productFlow]

theorem productFlow_zero {k : ℕ} (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c))
    (θ : Space k → ℝ) (x : Space (k+2)) : productFlow k Φ θ 0 x = x := by
  simp [productFlow, (hΦ _).1]

theorem productFlow_solves {k : ℕ} (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c))
    (θ : Space k → ℝ) (x : Space (k+2)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => productFlow k Φ θ s x)
      (productField k F θ t (productFlow k Φ θ t x)) (Icc 0 1) t := by
  have h := ((hΦ (θ (split k x).2)).2 (split k x).1 t ht).prodMk
    (hasDerivWithinAt_const t (Icc (0:ℝ) 1) (split k x).2)
  have := (split k).symm.hasFDerivAt.comp_hasDerivWithinAt t h
  have e : productField k F θ t (productFlow k Φ θ t x) = (split k).symm
      (θ (split k x).2 • F t (Φ (θ (split k x).2) t (split k x).1), 0) := by
    simp [productField, productFlow]
  rw [e]
  exact this

theorem contDiff_productField {k : ℕ} (hFs : ContDiff ℝ ∞ (Function.uncurry F))
    {θ : Space k → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (Function.uncurry (productField k F θ)) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × Space (k+2) => θ (split k q.2).2) :=
    hθ.comp (contDiff_snd.comp ((split k).contDiff.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × Space (k+2) => F q.1 (split k q.2).1) :=
    hFs.comp (contDiff_fst.prodMk (contDiff_fst.comp ((split k).contDiff.comp contDiff_snd)))
  exact (split k).symm.contDiff.comp ((h1.smul h2).prodMk contDiff_const)

/-- The maps of the flow on `ℝ^(k+2)` preserve volume. -/
theorem volume_image_productFlow {k : ℕ} (hFs : ContDiff ℝ ∞ (Function.uncurry F)) {R : ℝ}
    (hR : ∀ t p, p ∉ box R → F t p = 0) (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (F t) p = 0)
    (hΦ : ∀ c, IsFlow (fun t p => c • F t p) (Φ c)) {θ : Space k → ℝ} (hθ : Continuous θ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Ω : Set (Space (k+2))} (hΩ : MeasurableSet Ω) :
    volume (productFlow k Φ θ t '' Ω) = volume Ω := by
  have hmp := measurePreserving_split k
  have hΩ' : MeasurableSet (split k '' Ω) := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    exact (split k).symm.continuous.measurable hΩ
  have e : productFlow k Φ θ t '' Ω = (split k).symm ''
      ((fun y : Plane × Space k => (Φ (θ y.2) t y.1, y.2)) '' (split k '' Ω)) := by
    simp only [image_image]
    rfl
  have hU := volume_image_product hFs hR hdiv hΦ hθ ht hΩ'
  have hUm : MeasurableSet
      ((fun y : Plane × Space k => (Φ (θ y.2) t y.1, y.2)) '' (split k '' Ω)) := by
    have hF : BoundedLipschitz F := boundedLipschitz_of_support hFs hR
    have hT : Continuous (fun y : Plane × Space k => (Φ (θ y.2) t y.1, y.2)) :=
      ((continuous_scaledFlow hF hΦ ht).comp
        (continuous_fst.prodMk (hθ.comp continuous_snd))).prodMk continuous_snd
    refine hΩ'.image_of_continuousOn_injOn hT.continuousOn (fun y _ y' _ h => ?_)
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact Prod.ext (injective_scaledFlow hFs hR hΦ _ ht h1) h2
  rw [e, ContinuousLinearEquiv.image_symm_eq_preimage, hmp.measure_preimage hUm.nullMeasurableSet,
    hU, ← hmp.measure_preimage hΩ'.nullMeasurableSet,
    preimage_image_eq _ (split k).injective]

/-! ### Total variation -/

theorem frobenius_nonneg {m : ℕ} (L : Space m →L[ℝ] Space m) : 0 ≤ frobenius L :=
  Real.sqrt_nonneg _

theorem continuous_frobenius {m : ℕ} : Continuous (frobenius : (Space m →L[ℝ] Space m) → ℝ) := by
  unfold frobenius
  fun_prop

theorem frobenius_le_norm {m : ℕ} (L : Space m →L[ℝ] Space m) :
    frobenius L ≤ Real.sqrt m * ‖L‖ := by
  unfold frobenius
  calc Real.sqrt (∑ i, ‖L (EuclideanSpace.single i (1:ℝ))‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin m, ‖L‖ ^ 2) := by
        gcongr with i
        calc ‖L (EuclideanSpace.single i (1:ℝ))‖ ≤ ‖L‖ * ‖EuclideanSpace.single i (1:ℝ)‖ :=
              L.le_opNorm _
          _ = ‖L‖ := by simp
    _ = Real.sqrt m * ‖L‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem norm_le_frobenius {m : ℕ} (L : Space m →L[ℝ] Space m) : ‖L‖ ≤ m * frobenius L := by
  have hcol : ∀ i, ‖L (EuclideanSpace.single i (1:ℝ))‖ ≤ frobenius L := fun i => by
    unfold frobenius
    calc ‖L (EuclideanSpace.single i (1:ℝ))‖
        = Real.sqrt (‖L (EuclideanSpace.single i (1:ℝ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun j => ‖L (EuclideanSpace.single j (1:ℝ))‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
  refine L.opNorm_le_bound (by have := frobenius_nonneg L; positivity) (fun v => ?_)
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  calc ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i (1:ℝ))‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • L (EuclideanSpace.single i (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖v‖ * frobenius L := by
        gcongr with i
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = m * frobenius L * ‖v‖ := by simp; ring

/-- A pointwise bound for the Frobenius norm of the differential of `(θ(w) f(t,z), 0)`. -/
theorem frobenius_productField_le (k : ℕ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (F : ℝ → Plane → Plane) (θ : Space k → ℝ), ContDiff ℝ ∞ (Function.uncurry F) →
      ContDiff ℝ ∞ θ → (∀ w, 0 ≤ θ w) → ∀ t x,
      frobenius (fderiv ℝ (productField k F θ t) x) ≤
        A * (frobenius (fderiv ℝ (F t) (split k x).1) * θ (split k x).2) +
          B * (‖F t (split k x).1‖ * ‖fderiv ℝ θ (split k x).2‖) := by
  let J : Plane →L[ℝ] Space (k+2) :=
    ((split k).symm : Plane × Space k →L[ℝ] Space (k+2)).comp
      (ContinuousLinearMap.inl ℝ Plane (Space k))
  let P : Space (k+2) →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ Plane (Space k)).comp (split k : Space (k+2) →L[ℝ] Plane × Space k)
  let Q : Space (k+2) →L[ℝ] Space k :=
    (ContinuousLinearMap.snd ℝ Plane (Space k)).comp (split k : Space (k+2) →L[ℝ] Plane × Space k)
  refine ⟨Real.sqrt (k+2:ℕ) * ‖J‖ * (2 * ‖P‖), Real.sqrt (k+2:ℕ) * ‖J‖ * ‖Q‖, by positivity,
    by positivity, ?_⟩
  intro F θ hFs hθ hθ0 t x
  have hFt : ContDiff ℝ ∞ (F t) := hFs.comp (contDiff_const.prodMk contDiff_id)
  have dF : HasFDerivAt (F t) (fderiv ℝ (F t) (P x)) (P x) :=
    (hFt.differentiable (by simp) _).hasFDerivAt
  have dθ : HasFDerivAt θ (fderiv ℝ θ (Q x)) (Q x) := (hθ.differentiable (by simp) _).hasFDerivAt
  have hG := J.hasFDerivAt.comp x ((dθ.comp x Q.hasFDerivAt).smul (dF.comp x P.hasFDerivAt))
  have eq : productField k F θ t = J ∘ ((θ ∘ Q) • (F t ∘ P)) := by
    funext y
    rfl
  rw [eq, hG.fderiv]
  change frobenius _ ≤ _ * (frobenius (fderiv ℝ (F t) (P x)) * θ (Q x)) +
    _ * (‖F t (P x)‖ * ‖fderiv ℝ θ (Q x)‖)
  set D := fderiv ℝ (F t) (P x)
  set Dθ := fderiv ℝ θ (Q x)
  have h1 := frobenius_le_norm (J.comp ((θ ∘ Q) x • D.comp P + (Dθ.comp Q).smulRight ((F t ∘ P) x)))
  have h2 : ‖J.comp ((θ ∘ Q) x • D.comp P + (Dθ.comp Q).smulRight ((F t ∘ P) x))‖ ≤
      ‖J‖ * (θ (Q x) * (‖D‖ * ‖P‖) + ‖Dθ‖ * ‖Q‖ * ‖F t (P x)‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (hθ0 _)]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (hθ0 _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
  have h3 : ‖D‖ ≤ 2 * frobenius D := by simpa using norm_le_frobenius D
  calc _ ≤ Real.sqrt (k+2:ℕ) * (‖J‖ * (θ (Q x) * (‖D‖ * ‖P‖) + ‖Dθ‖ * ‖Q‖ * ‖F t (P x)‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (k+2:ℕ) *
        (‖J‖ * (θ (Q x) * ((2 * frobenius D) * ‖P‖) + ‖Dθ‖ * ‖Q‖ * ‖F t (P x)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (hθ0 _)) _)
          (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A bound for the integral over `ℝ^(k+2)` of the Frobenius norm of the differential of
`(θ(w) f(t,z), 0)`, by Tonelli's theorem. -/
theorem lintegral_productField_le (k : ℕ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (F : ℝ → Plane → Plane) (θ : Space k → ℝ), ContDiff ℝ ∞ (Function.uncurry F) →
      ContDiff ℝ ∞ θ → (∀ w, 0 ≤ θ w) → ∀ t,
      ∫⁻ x, ENNReal.ofReal (frobenius (fderiv ℝ (productField k F θ t) x)) ≤
        ENNReal.ofReal A * (∫⁻ z, ENNReal.ofReal (frobenius (fderiv ℝ (F t) z))) *
            (∫⁻ w, ENNReal.ofReal (θ w)) +
          ENNReal.ofReal B * (∫⁻ z, ENNReal.ofReal ‖F t z‖) *
            (∫⁻ w, ENNReal.ofReal ‖fderiv ℝ θ w‖) := by
  obtain ⟨A, B, hA, hB, h⟩ := frobenius_productField_le k
  refine ⟨A, B, hA, hB, fun F θ hFs hθ hθ0 t => ?_⟩
  have hFt : ContDiff ℝ ∞ (F t) := hFs.comp (contDiff_const.prodMk contDiff_id)
  let a : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal A * ENNReal.ofReal (frobenius (fderiv ℝ (F t) z))
  let b : Space k → ℝ≥0∞ := fun w => ENNReal.ofReal (θ w)
  let c : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal B * ENNReal.ofReal ‖F t z‖
  let d : Space k → ℝ≥0∞ := fun w => ENNReal.ofReal ‖fderiv ℝ θ w‖
  have ha : Measurable a := measurable_const.mul
    (continuous_frobenius.comp (hFt.continuous_fderiv (by simp))).measurable.ennreal_ofReal
  have hb : Measurable b := hθ.continuous.measurable.ennreal_ofReal
  have hc : Measurable c := measurable_const.mul hFt.continuous.measurable.norm.ennreal_ofReal
  have hd : Measurable d := (hθ.continuous_fderiv (by simp)).norm.measurable.ennreal_ofReal
  have hab : Measurable (fun y : Plane × Space k => a y.1 * b y.2) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have hcd : Measurable (fun y : Plane × Space k => c y.1 * d y.2) :=
    (hc.comp measurable_fst).mul (hd.comp measurable_snd)
  have pt : ∀ x, ENNReal.ofReal (frobenius (fderiv ℝ (productField k F θ t) x)) ≤
      (fun y : Plane × Space k => a y.1 * b y.2 + c y.1 * d y.2) (split k x) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (h F θ hFs hθ hθ0 t x)).trans
      (ENNReal.ofReal_add_le.trans (le_of_eq ?_))
    simp only [a, b, c, d]
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (frobenius_nonneg _), ENNReal.ofReal_mul hB,
      ENNReal.ofReal_mul (norm_nonneg _), mul_assoc, mul_assoc]
  calc ∫⁻ x, ENNReal.ofReal (frobenius (fderiv ℝ (productField k F θ t) x))
      ≤ ∫⁻ x, (fun y : Plane × Space k => a y.1 * b y.2 + c y.1 * d y.2) (split k x) :=
        lintegral_mono pt
    _ = ∫⁻ y : Plane × Space k, a y.1 * b y.2 + c y.1 * d y.2 :=
        (measurePreserving_split k).lintegral_comp (hab.add hcd)
    _ = (∫⁻ z, a z) * (∫⁻ w, b w) + (∫⁻ z, c z) * (∫⁻ w, d w) := by
        rw [lintegral_add_left hab,
          Measure.volume_eq_prod, lintegral_prod_mul ha.aemeasurable hb.aemeasurable,
          lintegral_prod_mul hc.aemeasurable hd.aemeasurable]
    _ = _ := by
        simp only [a, c]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem box_eq (R : ℝ) : box R = WithLp.ofLp ⁻¹' Icc (fun _ : Fin 2 => -R) (fun _ => R) := by
  ext p
  simp only [box, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, abs_le]
  tauto

theorem measurableSet_box (R : ℝ) : MeasurableSet (box R) := by
  rw [box_eq]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measurable measurableSet_Icc

theorem volume_box_le (R : ℝ) : volume (box R) ≤ ENNReal.ofReal ((2 * R) ^ 2) := by
  rw [box_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [sub_neg_eq_add]
  rcases le_or_gt 0 R with hR | hR
  · rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le

/-- The integral of the speed of a field bounded by `M` and supported in `[-R,R]²`. -/
theorem lintegral_norm_le {F : ℝ → Plane → Plane} {R M : ℝ} (hR : ∀ t p, p ∉ box R → F t p = 0)
    {t : ℝ} (hM : ∀ p, ‖F t p‖ ≤ M) (hM0 : 0 ≤ M) :
    ∫⁻ z, ENNReal.ofReal ‖F t z‖ ≤ ENNReal.ofReal (M * (2 * R) ^ 2) := by
  calc ∫⁻ z, ENNReal.ofReal ‖F t z‖ ≤ ∫⁻ z, (box R).indicator (fun _ => ENNReal.ofReal M) z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ box R
        · rw [indicator_of_mem hz]
          exact ENNReal.ofReal_le_ofReal (hM z)
        · rw [indicator_of_notMem hz, hR t z hz, norm_zero, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal M * volume (box R) := lintegral_indicator_const (measurableSet_box R) _
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((2 * R) ^ 2) := by
        gcongr
        exact volume_box_le R
    _ = _ := (ENNReal.ofReal_mul hM0).symm

/-- A smooth bump function on `ℝ^k`, equal to one on the closed ball of radius `k + 1`. -/
def bump (k : ℕ) : ContDiffBump (0 : Space k) := ⟨k + 1, k + 2, by positivity, by linarith⟩

theorem lintegral_bump_lt_top (k : ℕ) : ∫⁻ w, ENNReal.ofReal (bump k w) < ⊤ :=
  ((bump k).continuous.integrable_of_hasCompactSupport (bump k).hasCompactSupport).lintegral_lt_top

theorem lintegral_fderiv_bump_lt_top (k : ℕ) :
    ∫⁻ w, ENNReal.ofReal ‖fderiv ℝ (bump k) w‖ < ⊤ :=
  ((((bump k).contDiff : ContDiff ℝ ∞ (bump k)).continuous_fderiv (by simp)).norm
    |>.integrable_of_hasCompactSupport
    ((bump k).hasCompactSupport.fderiv (𝕜 := ℝ)).norm).lintegral_lt_top

end Bressan.Separation.Dimension
