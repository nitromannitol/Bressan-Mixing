import Bressan.DoubleLog.Theorem
import Bressan.DoubleLog.Grid
import Bressan.DoubleLog.MovingDist
import Bressan.DoubleLog.UniformCost
import Bressan.DoubleLog.Mixing

/-! # Proposition 3 from the steps of Section 6

This file proves `bandEstimate_of`: Step 1 of Section 6 (`SmoothingStep`), Step 2 at one time
(`FrozenFieldStep`), the flows of frozen fields (`FrozenFlow`) and Step 3 on one time interval
(`EnergyGrowth`) imply Proposition 3 (`BandEstimate`). It chooses the grid (`exists_grid_lintegral`)
and the times `s_k` (a point below the average of `H` on each interval), chains the time intervals
(`interval_step`, `energy_chain`), and carries out Step 4.

Step 4 differs from the paper. The `L¹` error of `FrozenFieldStep` is `ν + ρ √(ν α₀)` instead of
`ν (1 + log⁺ (m/ν))`, and the gluing error is `ρ² (α₀/ρ + α₁)^{2/3} ν^{1/3}`. We bound both
pointwise by Young's inequality (`error_le`): with `s = J^{1/6}`, they are at most
`10²⁰ Λ² s⁻¹ (m̃ + s³ ν)`, which is linear in `m̃` and `ν`. So only the overlap counts and the
bound on `∫∫ ν` are needed, with no Jensen or Hölder inequality.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Bressan.DoubleLog

/-! ## Generic facts -/

/-- The identity map as an area-preserving map of the torus. -/
def AreaMap.id : AreaMap where
  toFun := _root_.id
  continuous := continuous_id
  bijective := Function.bijective_id
  equivariant := fun _ _ => rfl
  preserving := MeasurePreserving.id volume

/-- A continuous function on `ℝ × Plane`, periodic in the second variable, is bounded on
`[a, b] × Plane`. -/
theorem exists_bound_of_periodic_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ × Plane → E}
    (hg : Continuous g) (hper : ∀ t p k, g (t, p + lattice k) = g (t, p)) (a b : ℝ) :
    ∃ B, ∀ t ∈ Icc a b, ∀ p, ‖g (t, p)‖ ≤ B := by
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : Plane) 2) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, fun t ht p => ?_⟩
  let k : Fin 2 → ℤ := fun i => -⌊p i⌋
  have hk : ∀ i, (p + lattice k) i = Int.fract (p i) := fun i => by
    simp [k, lattice, ← Int.self_sub_floor, sub_eq_add_neg]
  rw [← hper t p k]
  apply hB
  refine ⟨ht, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h0 := hk 0
  have h1 := hk 1
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0, h1]
  have a0 := Int.fract_nonneg (p 0)
  have a1 := Int.fract_lt_one (p 0)
  have b0 := Int.fract_nonneg (p 1)
  have b1 := Int.fract_lt_one (p 1)
  nlinarith

/-- The velocity of a flow is Lipschitz in time on `[0, 1]`, uniformly in space. -/
theorem exists_velocity_lipschitz (X : IncompressibleFlow) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖X.velocity t x - X.velocity s x‖ ≤ B * |t - s| := by
  have hd : ContDiff ℝ 1 (Function.uncurry X.velocity) := X.smoothVelocity.of_le (by simp)
  set g : ℝ × Plane → Plane := fun q => fderiv ℝ (Function.uncurry X.velocity) q (1, 0)
  have hgc : Continuous g :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hper : ∀ t p k, g (t, p + lattice k) = g (t, p) := by
    intro t p k
    have hF : (fun q : ℝ × Plane => Function.uncurry X.velocity (q + ((0 : ℝ), lattice k))) =
        Function.uncurry X.velocity := by
      funext q; simp [Function.uncurry, X.periodic]
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := Function.uncurry X.velocity) (x := (t, p))
      ((0 : ℝ), lattice k)
    rw [hF] at h
    simp only [g]
    rw [h]
    simp
  obtain ⟨B₀, hB₀⟩ := exists_bound_of_periodic_Icc hgc hper 0 1
  refine ⟨max B₀ 0, le_max_right _ _, fun t ht s hs x => ?_⟩
  have hderiv : ∀ τ, HasDerivAt (fun σ => X.velocity σ x) (g (τ, x)) τ := by
    intro τ
    have h1 : HasFDerivAt (Function.uncurry X.velocity)
        (fderiv ℝ (Function.uncurry X.velocity) (τ, x)) (τ, x) :=
      (hd.differentiable one_ne_zero (τ, x)).hasFDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => ((σ, x) : ℝ × Plane)) ((1 : ℝ), (0 : Plane)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
    exact h1.comp_hasDerivAt τ h2
  have hb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖g (τ, x)‖ ≤ max B₀ 0 :=
    fun τ hτ => (hB₀ τ hτ x).trans (le_max_left _ _)
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => X.velocity σ x) (fun τ _ => (hderiv τ).hasDerivWithinAt) hb hs ht
  simpa [Real.norm_eq_abs] using this

/-- The distance to a periodic set is periodic. -/
theorem infDist_add_lattice {A : Set Plane} (hA : IsPer A) (x : Plane) (k : Fin 2 → ℤ) :
    Metric.infDist (x + lattice k) A = Metric.infDist x A := by
  have hiso : Isometry (fun y : Plane => y + lattice k) := isometry_add_right _
  have himg : (fun y : Plane => y + lattice k) '' A = A := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (hA a k).2 ha
    · intro hy
      refine ⟨y + lattice (-k), ?_, ?_⟩
      · have := (hA (y + lattice (-k)) k).1
        rw [add_assoc, ← lattice_add, neg_add_cancel, lattice_zero, add_zero] at this
        exact this hy
      · simp only [add_assoc, ← lattice_add, neg_add_cancel, lattice_zero, add_zero]
  have := Metric.infDist_image hiso (x := x) (t := A)
  rwa [himg] at this

/-! ## Integrals over disks -/

/-- Translating a disk. -/
theorem lintegral_ball_add (φ : Plane → ℝ≥0∞) (y a : Plane) (r : ℝ) :
    ∫⁻ z in Metric.ball (y + a) r, φ z = ∫⁻ z in Metric.ball y r, φ (z + a) := by
  have hmp : MeasurePreserving (fun z : Plane => z + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun z : Plane => z + a) ⁻¹' Metric.ball (y + a) r = Metric.ball y r := by
    ext z; simp [Metric.mem_ball]
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight a) φ, hpre]

/-- The integral over `B_r(y)` of a jointly measurable function of `(y, z)` is measurable. -/
theorem measurable_lintegral_ball {α : Type*} [MeasurableSpace α] {F : α → Plane → Plane → ℝ≥0∞}
    (hF : Measurable (fun q : α × Plane × Plane => F q.1 q.2.1 q.2.2)) (r : ℝ) :
    Measurable (fun q : α × Plane => ∫⁻ z in Metric.ball q.2 r, F q.1 q.2 z) := by
  have e : (fun q : α × Plane => ∫⁻ z in Metric.ball q.2 r, F q.1 q.2 z) =
      fun q => ∫⁻ z, (if dist z q.2 < r then F q.1 q.2 z else 0) := by
    funext q
    rw [← lintegral_indicator measurableSet_ball]
    rfl
  rw [e]
  refine Measurable.lintegral_prod_right' (f := fun p : (α × Plane) × Plane =>
    if dist p.2 p.1.2 < r then F p.1.1 p.1.2 p.2 else 0) ?_
  have hd : Measurable (fun p : (α × Plane) × Plane => dist p.2 p.1.2) :=
    measurable_dist.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  refine Measurable.ite (measurableSet_lt hd measurable_const) ?_ measurable_const
  exact hF.comp (f := fun p : (α × Plane) × Plane => (p.1.1, p.1.2, p.2))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The integral of a continuous nonnegative function over a disk, as a lower integral. -/
theorem ofReal_integral_ball {g : Plane → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (y : Plane) (r : ℝ) :
    ENNReal.ofReal (∫ z in Metric.ball y r, g z) =
      ∫⁻ z in Metric.ball y r, ENNReal.ofReal (g z) := by
  have hi : IntegrableOn g (Metric.closedBall y r) :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall y r)
  have hi' : IntegrableOn g (Metric.ball y r) := hi.mono_set Metric.ball_subset_closedBall
  exact ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hg0)

/-- The integral of a continuous nonnegative function over the cell, as a lower integral. -/
theorem ofReal_integral_cell {g : Plane → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (∫ z in unitCell, g z) = ∫⁻ z in unitCell, ENNReal.ofReal (g z) :=
  ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hg) (ae_of_all _ hg0)

/-- The grid can be chosen so that the sum over its points of a time integral over disks is at most
the average. -/
theorem exists_grid_lintegral {F : ℝ → Plane → Plane → ℝ≥0∞}
    (hF : Measurable (fun q : ℝ × Plane × Plane => F q.1 q.2.1 q.2.2))
    (hper : ∀ t y z k, F t (y + lattice k) (z + lattice k) = F t y z)
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) (r : ℝ) {A : ℝ≥0∞}
    (hA : ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in unitCell, ∫⁻ z in Metric.ball y r, F t y z ≤ A) :
    ∃ ξ : Plane, ∑ ℓ : Fin N × Fin N,
        ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ z in Metric.ball (gridPt ξ ρ ℓ) r, F t (gridPt ξ ρ ℓ) z ≤
      ENNReal.ofReal (1 / (4 * ρ ^ 2)) * A := by
  have hm := measurable_lintegral_ball hF r
  set φ : ℝ × Plane → ℝ≥0∞ := fun q => ∫⁻ z in Metric.ball q.2 r, F q.1 q.2 z with hφ
  set g : Plane → ℝ≥0∞ := fun y => ∫⁻ t in Icc (0 : ℝ) 1, φ (t, y) with hgdef
  have hg : Measurable g := hm.lintegral_prod_left'
  have hgper : ∀ y k, g (y + lattice k) = g y := by
    intro y k
    simp only [hgdef, hφ]
    congr 1
    funext t
    rw [lintegral_ball_add]
    simp only [hper]
  obtain ⟨ξ, hξ⟩ := exists_grid_le hg hgper hN hρ
  refine ⟨ξ, hξ.trans ?_⟩
  gcongr
  have hsw : Measurable (Function.uncurry fun (y : Plane) (t : ℝ) => φ (t, y)) :=
    hm.comp measurable_swap
  calc ∫⁻ y in unitCell, g y
      = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in unitCell, φ (t, y) :=
        lintegral_lintegral_swap hsw.aemeasurable
    _ ≤ A := hA

/-! ## Step 4: the sums over the grid -/

theorem overlap_le {ρ a c : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hc : 3.15 * (a + 1.415) ^ 2 / 4 ≤ c) :
    Real.pi * (a * ρ + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2) ≤ c := by
  have h2 : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e : Real.pi * (a * ρ + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2) =
      Real.pi * (a + Real.sqrt 2) ^ 2 / 4 := by field_simp
  rw [e]
  have hsq : (a + Real.sqrt 2) ^ 2 ≤ (a + 1.415) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have hpi := Real.pi_lt_d2
  calc Real.pi * (a + Real.sqrt 2) ^ 2 / 4 ≤ 3.15 * (a + 1.415) ^ 2 / 4 := by
        gcongr
    _ ≤ c := hc

/-- The integral over `[0, 1)` of the sum over the grid of the integrals of `f t` over the disks of
radius `r` is at most `c M`, if the cell integral of `f t` is at most `D t` and `∫₀¹ D ≤ M`. -/
theorem lintegral_sum_ball_le {f : ℝ → Plane → ℝ}
    (hf : Continuous (fun q : ℝ × Plane => f q.1 q.2)) (hf0 : ∀ t z, 0 ≤ f t z)
    (hper : ∀ t z k, f t (z + lattice k) = f t z) {N : ℕ} (hN : 1000 ≤ N) {ρ : ℝ}
    (hρ : 2 * ρ * N = 1) (ξ : Plane) {r c M : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 100 * ρ)
    (hc : Real.pi * (r + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2) ≤ c) {D : ℝ → ℝ}
    (hDm : Measurable D) (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∫ z in unitCell, f t z ≤ D t)
    (hDint : ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (D t) ≤ ENNReal.ofReal M) :
    ∫⁻ t in Ico (0 : ℝ) 1, ∑ ℓ : Fin N × Fin N,
        ENNReal.ofReal (∫ z in Metric.ball (gridPt ξ ρ ℓ) r, f t z) ≤
      ENNReal.ofReal c * ENNReal.ofReal M := by
  have hft : ∀ t, Continuous (f t) := fun t => hf.comp (continuous_const.prodMk continuous_id)
  calc ∫⁻ t in Ico (0 : ℝ) 1, ∑ ℓ : Fin N × Fin N,
        ENNReal.ofReal (∫ z in Metric.ball (gridPt ξ ρ ℓ) r, f t z)
      ≤ ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal (D t) := by
        refine setLIntegral_mono (measurable_const.mul (ENNReal.measurable_ofReal.comp hDm))
          fun t ht => ?_
        simp_rw [ofReal_integral_ball (hft t) (hf0 t)]
        have hm : Measurable fun z => ENNReal.ofReal (f t z) :=
          ENNReal.measurable_ofReal.comp (hft t).measurable
        refine (sum_lintegral_ball_grid_le hm (fun z k => by rw [hper]) hN hρ ξ hr0 hr).trans ?_
        rw [← ofReal_integral_cell (hft t) (hf0 t)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc)
          (ENNReal.ofReal_le_ofReal (hD t (Ico_subset_Icc_self ht)))
    _ = ENNReal.ofReal c * ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (D t) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hDm)
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal M := by gcongr

/-! ## One time interval -/

/-- One interval `[t₀, t₁]` of Step 3: the disks follow the flow of a frozen field `w`, whose
deformation term is bounded by `Sh` as in `FrozenFieldStep`. If `(1/δ) ‖b(t) − w‖_{L¹} ≤ A` on the
interval and the average of `Sh` over the moving disks is at most `B` for every area-preserving
map, the energy grows by at most `(t₁ − t₀)(A + B)`, starting from any area-preserving map. -/
theorem interval_step (hff : FrozenFlow) (heg : EnergyGrowth) (X : IncompressibleFlow)
    {ρ δ t₀ t₁ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ ≤ 1/8) (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁)
    (h1 : t₁ ≤ 1) {w : Plane → Plane} (hw : ContDiff ℝ ∞ w)
    (hwper : ∀ p k, w (p + lattice k) = w p) (hwdiv : ∀ x, divergence w x = 0)
    {Sh : (Plane → ℝ) → Plane → ℝ≥0∞}
    (hSp : ∀ (C : Set Plane) (z p : Plane), p ∈ C → 0 < dist z p → dist z p ≤ ρ →
      dist z p = Metric.infDist z C →
      ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤
        Sh (fun x => Metric.infDist x C) z)
    (hSm : ∀ D : ℝ → Plane → Plane → ℝ,
      Measurable (fun q : ℝ × Plane × Plane => D q.1 q.2.1 q.2.2) →
      Measurable (fun q : ℝ × Plane × Plane => Sh (fun x => D q.1 x q.2.2) q.2.1))
    (hSper : ∀ d : Plane → ℝ, (∀ x k, d (x + lattice k) = d x) →
      ∀ z k, Sh d (z + lattice k) = Sh d z)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ t ∈ Ioo t₀ t₁,
      ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ ≤ ENNReal.ofReal A)
    (hB : ∀ Φ : AreaMap,
      ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
          ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Φ '' periodicBall c ρ),
            Sh (fun x => Metric.infDist x (Φ '' periodicBall c ρ)ᶜ) z ≤ ENNReal.ofReal B)
    (Φ₀ : AreaMap) :
    ∃ Φ₁ : AreaMap, energy ρ δ (X.trajectory t₁) Φ₁ ≤
      energy ρ δ (X.trajectory t₀) Φ₀ + ENNReal.ofReal ((t₁ - t₀) * (A + B)) := by
  obtain ⟨Ψ, hΨ0, hΨc, hΨd⟩ := hff w hw hwper hwdiv Φ₀ t₀ t₁ h01 (by linarith)
  set S : ℝ → Plane → Plane → ℝ≥0∞ := fun t z c =>
    Sh (fun x => Metric.infDist x (Ψ (Set.projIcc t₀ t₁ h01 t) '' periodicBall c ρ)ᶜ) z with hSdef
  have hSmeas : Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2) :=
    hSm (fun t x c => Metric.infDist x (Ψ (Set.projIcc t₀ t₁ h01 t) '' periodicBall c ρ)ᶜ)
      (measurable_infDist_projIcc Ψ h01 hw.continuous hwper hΨc hΨd (hδ.trans hδρ) hρ)
  have hSperS : ∀ t z c k, S t (z + lattice k) c = S t z c := by
    intro t z c k
    apply hSper
    intro x k'
    exact infDist_add_lattice
      ((AreaMap.isPer_image _ (isPer_periodicBall c ρ)).compl) x k'
  have hproj : ∀ t ∈ Ioo t₀ t₁, ((Set.projIcc t₀ t₁ h01 t : ℝ)) = t := fun t ht =>
    congrArg Subtype.val (Set.projIcc_of_mem h01 (Ioo_subset_Icc_self ht))
  have hSbound : ∀ t ∈ Ioo t₀ t₁, ∀ c z p, p ∉ Ψ t '' periodicBall c ρ → δ < dist z p →
      dist z p ≤ ρ → dist z p = Metric.infDist z (Ψ t '' periodicBall c ρ)ᶜ →
      ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤ S t z c := by
    intro t ht c z p hp hδp hpρ hpd
    simp only [hSdef, hproj t ht]
    exact hSp _ z p hp (hδ.trans hδp) hpρ hpd
  have key := heg X ρ δ t₀ t₁ Ψ w S hδ hδρ hρ h0 h01 h1 hw.continuous hwper hΨc hΨd hSmeas
    hSperS hSbound
  refine ⟨Ψ t₁, ?_⟩
  have hΨ0' : ((Ψ t₀ : AreaMap) : Plane → Plane) = Φ₀ := hΨ0
  rw [hΨ0'] at key
  refine key.trans (add_le_add le_rfl ?_)
  calc ∫⁻ t in Ioo t₀ t₁,
        ((ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ) +
          ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
            ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Ψ t '' periodicBall c ρ), S t z c)
      ≤ ∫⁻ _t in Ioo t₀ t₁, ENNReal.ofReal (A + B) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        rw [ENNReal.ofReal_add hA0 hB0]
        refine add_le_add (hA t ht) ?_
        have := hB (Ψ t)
        simp only [hSdef, hproj t ht]
        exact this
    _ = ENNReal.ofReal ((t₁ - t₀) * (A + B)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith), mul_comm]

/-- `gradientSize` is continuous. -/
theorem gradientSize_continuous : Continuous gradientSize := by
  unfold gradientSize
  fun_prop

/-- `offPart` is jointly continuous. -/
theorem offPart_continuous :
    Continuous (fun p : (Plane →L[ℝ] Plane) × (Plane →L[ℝ] Plane) => offPart p.1 p.2) := by
  unfold offPart frobInner
  fun_prop

/-- The derivative of a periodic function is periodic. -/
theorem fderiv_add_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (hper : ∀ p k, f (p + lattice k) = f p) (z : Plane) (k : Fin 2 → ℤ) :
    fderiv ℝ f (z + lattice k) = fderiv ℝ f z := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := z) (lattice k)
  have hF : (fun x => f (x + lattice k)) = f := funext fun x => hper x k
  rw [hF] at h
  exact h.symm

/-! ## The scales `j` and `j + 1` -/

theorem scaleρ_succ_eq {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) :
    scaleρ Λ (j + 1) = scaleρ Λ j / ⌈16000 * Λ⌉₊ := by
  have hc : (0 : ℝ) < ⌈16000 * Λ⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr (by linarith)
  unfold scaleρ gridN
  push_cast
  rw [pow_succ]
  field_simp

theorem ceil_ge_16000 {Λ : ℝ} (hΛ : 1 < Λ) : (16000 : ℝ) ≤ ⌈16000 * Λ⌉₊ :=
  (by linarith : (16000 : ℝ) ≤ 16000 * Λ).trans (Nat.le_ceil _)

theorem scaleρ_succ_le {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) :
    320 * scaleρ Λ (j + 1) ≤ scaleρ Λ j := by
  rw [scaleρ_succ_eq hΛ]
  have := ceil_ge_16000 hΛ
  have hρ := scaleρ_pos hΛ j
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem scaleρ_le_succ {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) :
    scaleρ Λ j ≤ 101 * Λ * (160 * scaleρ Λ (j + 1)) := by
  rw [scaleρ_succ_eq hΛ]
  have h16 := ceil_ge_16000 hΛ
  have hρ := scaleρ_pos hΛ j
  have hc : (⌈16000 * Λ⌉₊ : ℝ) < 16000 * Λ + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [show 101 * Λ * (160 * (scaleρ Λ j / ⌈16000 * Λ⌉₊)) =
    16160 * Λ * scaleρ Λ j / ⌈16000 * Λ⌉₊ by ring, le_div_iff₀ (by linarith)]
  nlinarith

/-! ## Chaining the time intervals -/

/-- If, on each interval `[i/K, (i+1)/K]`, the energy grows by at most `1/(4K) + ∫ H` starting from
any area-preserving map, then some area-preserving map has energy at most `E₀ + 1/4 + ∫₀¹ H` at
time one. -/
theorem energy_chain (X : IncompressibleFlow) {ρ δ : ℝ} {K : ℕ} (hK : 0 < K) (H : ℝ → ℝ≥0∞)
    {E₀ : ℝ≥0∞} (h0 : energy ρ δ (X.trajectory 0) AreaMap.id ≤ E₀)
    (hstep : ∀ i < K, ∀ Φ₀ : AreaMap, ∃ Φ₁ : AreaMap,
      energy ρ δ (X.trajectory (((i + 1 : ℕ) : ℝ) / K)) Φ₁ ≤
        energy ρ δ (X.trajectory ((i : ℝ) / K)) Φ₀ + ENNReal.ofReal (1 / (4 * K)) +
          ∫⁻ t in Ico ((i : ℝ) / K) (((i + 1 : ℕ) : ℝ) / K), H t) :
    ∃ Φ : AreaMap, energy ρ δ (X.trajectory 1) Φ ≤
      E₀ + ENNReal.ofReal (1 / 4) + ∫⁻ t in Ico (0 : ℝ) 1, H t := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have claim : ∀ n ≤ K, ∃ Φ : AreaMap, energy ρ δ (X.trajectory ((n : ℝ) / K)) Φ ≤
      E₀ + ENNReal.ofReal (n / (4 * K)) + ∫⁻ t in Ico (0 : ℝ) ((n : ℝ) / K), H t := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨AreaMap.id, ?_⟩
      simp only [Nat.cast_zero, zero_div, ENNReal.ofReal_zero, add_zero, Ico_self,
        Measure.restrict_empty, lintegral_zero_measure]
      exact h0
    | succ n ih =>
      intro hn
      obtain ⟨Φ, hΦ⟩ := ih (by omega)
      obtain ⟨Φ₁, hΦ₁⟩ := hstep n (by omega) Φ
      refine ⟨Φ₁, hΦ₁.trans ?_⟩
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / K := by positivity
      have hn1 : (n : ℝ) / K ≤ ((n + 1 : ℕ) : ℝ) / K := by
        gcongr; linarith
      have hU : Ico (0 : ℝ) ((n : ℝ) / K) ∪ Ico ((n : ℝ) / K) (((n + 1 : ℕ) : ℝ) / K) =
          Ico 0 (((n + 1 : ℕ) : ℝ) / K) := Ico_union_Ico_eq_Ico hn0 hn1
      rw [← hU, lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      have hq : ENNReal.ofReal ((n + 1 : ℕ) / (4 * K)) =
          ENNReal.ofReal (n / (4 * K)) + ENNReal.ofReal (1 / (4 * K)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        push_cast
        ring
      rw [hq]
      calc energy ρ δ (X.trajectory ((n : ℝ) / K)) Φ + ENNReal.ofReal (1 / (4 * K)) +
            ∫⁻ t in Ico ((n : ℝ) / K) (((n + 1 : ℕ) : ℝ) / K), H t
          ≤ (E₀ + ENNReal.ofReal (n / (4 * K)) + ∫⁻ t in Ico (0 : ℝ) ((n : ℝ) / K), H t) +
              ENNReal.ofReal (1 / (4 * K)) +
              ∫⁻ t in Ico ((n : ℝ) / K) (((n + 1 : ℕ) : ℝ) / K), H t := by
            gcongr
        _ = _ := by ring
  obtain ⟨Φ, hΦ⟩ := claim K le_rfl
  refine ⟨Φ, ?_⟩
  have hKK : (K : ℝ) / K = 1 := div_self hKr.ne'
  have h4 : (K : ℝ) / (4 * K) = 1 / 4 := by field_simp
  rw [hKK, h4] at hΦ
  exact hΦ

/-! ## The error terms of Step 4 -/

/-- Young's inequality `P^{2/3} ν^{1/3} ≤ (2/3) κ P + (1/3) ν / κ²`. -/
theorem rpow_two_thirds_mul_le {P ν κ : ℝ} (hP : 0 ≤ P) (hν : 0 ≤ ν) (hκ : 0 < κ) :
    P ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ) ≤ 2/3 * (κ * P) + 1/3 * (ν / κ ^ 2) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2/3) (w₂ := 1/3) (p₁ := κ * P)
    (p₂ := ν / κ ^ 2) (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have hk2 : (κ ^ 2) ^ (1/3 : ℝ) = κ ^ (2/3 : ℝ) := by
    rw [← Real.rpow_natCast_mul hκ.le]; norm_num
  have hkpos : 0 < κ ^ (2/3 : ℝ) := Real.rpow_pos_of_pos hκ _
  rw [Real.mul_rpow hκ.le hP, Real.div_rpow hν (by positivity), hk2] at h
  calc P ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ)
      = κ ^ (2/3 : ℝ) * P ^ (2/3 : ℝ) * (ν ^ (1/3 : ℝ) / κ ^ (2/3 : ℝ)) := by
        field_simp
    _ ≤ _ := h

/-- The error terms of one disk at one time: with `α₀ = 10 m̃ / σ²` and `α₁ = 10 m̃ / σ³`, the
`L¹` error of `FrozenFieldStep` divided by `δ = ρ / Λ` and its gluing error are at most
`10²⁰ Λ² s⁻¹ (m̃ + s³ ν)`, for every `s ≥ 1` (we take `s = J^{1/6}`). -/
theorem error_le {Λ ρ σ s m ν : ℝ} (hΛ : 1 ≤ Λ) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hρσ : ρ ≤ 101 * Λ * σ) (hs : 1 ≤ s) (hm : 0 ≤ m) (hν : 0 ≤ ν) :
    10 ^ 8 * Λ * (ν + ρ * Real.sqrt (ν * (10 / σ ^ 2 * m))) +
        10 ^ 10 * ρ ^ 2 * ((10 / σ ^ 2 * m) / ρ + 10 / σ ^ 3 * m) ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ) ≤
      10 ^ 20 * Λ ^ 2 / s * (m + s ^ 3 * ν) := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hs0 : 0 < s := by linarith
  have hΛ0 : 0 < Λ := by linarith
  -- the first term
  have h1 : Λ * ν ≤ Λ ^ 2 / s * (s ^ 3 * ν) := by
    have : Λ ^ 2 / s * (s ^ 3 * ν) = Λ ^ 2 * s ^ 2 * ν := by field_simp
    rw [this]
    have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have : Λ ≤ Λ ^ 2 * s ^ 2 := by nlinarith
    nlinarith
  -- the second term
  have h2 : Λ * (ρ * Real.sqrt (ν * (10 / σ ^ 2 * m))) ≤
      101 * 5 * (Λ ^ 2 / s * (m + s ^ 3 * ν)) := by
    set X := 101 * Λ * (10 * m / s + s * ν) / 2 with hX
    have hX0 : 0 ≤ X := by positivity
    have hsq : ρ * Real.sqrt (ν * (10 / σ ^ 2 * m)) ≤ X := by
      have hρs : ρ * Real.sqrt (ν * (10 / σ ^ 2 * m)) =
          Real.sqrt ((ρ / σ) ^ 2 * (10 * ν * m)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [show ν * (10 / σ ^ 2 * m) = (10 * ν * m) / σ ^ 2 by ring,
          Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
        field_simp
      rw [hρs, Real.sqrt_le_left hX0]
      have hr : ρ / σ ≤ 101 * Λ := by rw [div_le_iff₀ hσ]; linarith
      have hr2 : (ρ / σ) ^ 2 ≤ (101 * Λ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr 2
      have hamgm : 10 * ν * m ≤ ((10 * m / s + s * ν) / 2) ^ 2 := by
        have e : 10 * ν * m = (10 * m / s) * (s * ν) := by field_simp
        rw [e]
        nlinarith [sq_nonneg (10 * m / s - s * ν)]
      calc (ρ / σ) ^ 2 * (10 * ν * m) ≤ (101 * Λ) ^ 2 * (10 * ν * m) :=
            mul_le_mul_of_nonneg_right hr2 (by positivity)
        _ ≤ (101 * Λ) ^ 2 * ((10 * m / s + s * ν) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
        _ = X ^ 2 := by rw [hX]; ring
    calc Λ * (ρ * Real.sqrt (ν * (10 / σ ^ 2 * m))) ≤ Λ * X :=
          mul_le_mul_of_nonneg_left hsq hΛ0.le
      _ ≤ 101 * 5 * (Λ ^ 2 / s * (m + s ^ 3 * ν)) := by
        rw [hX]
        have hsν : s * ν ≤ s ^ 3 * ν / s := by
          rw [show s ^ 3 * ν / s = s ^ 2 * ν by field_simp]
          have : s ≤ s ^ 2 := by nlinarith
          nlinarith
        have e : Λ ^ 2 / s * (m + s ^ 3 * ν) = Λ ^ 2 * (m / s) + Λ ^ 2 * (s ^ 3 * ν / s) := by
          ring
        rw [e]
        have hms : 0 ≤ m / s := by positivity
        have hm10 : 10 * m / s = 10 * (m / s) := by ring
        rw [hm10]
        have : Λ * (101 * Λ * (10 * (m / s) + s * ν) / 2) ≤
            Λ * (101 * Λ * (10 * (m / s) + s ^ 3 * ν / s) / 2) := by
          gcongr
        nlinarith [sq_nonneg Λ, mul_nonneg (sq_nonneg Λ) hms,
          mul_nonneg (sq_nonneg Λ) (show 0 ≤ s ^ 3 * ν / s by positivity)]
  -- the third term
  have h3 : ρ ^ 2 * ((10 / σ ^ 2 * m) / ρ + 10 / σ ^ 3 * m) ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ) ≤
      14 * 10 ^ 6 * (Λ ^ 2 / s * (m + s ^ 3 * ν)) := by
    have ha : (10 / σ ^ 2 * m) / ρ + 10 / σ ^ 3 * m ≤ 20 * m / σ ^ 3 := by
      have : (10 / σ ^ 2 * m) / ρ ≤ 10 * m / σ ^ 3 := by
        rw [div_le_div_iff₀ hρ (by positivity)]
        have : σ ^ 3 = σ ^ 2 * σ := by ring
        rw [this]
        have hσ2 : 0 ≤ 10 / σ ^ 2 * m * σ ^ 2 := by positivity
        calc 10 / σ ^ 2 * m * (σ ^ 2 * σ) = (10 / σ ^ 2 * m * σ ^ 2) * σ := by ring
          _ ≤ (10 / σ ^ 2 * m * σ ^ 2) * ρ := mul_le_mul_of_nonneg_left hσρ hσ2
          _ = 10 * m * ρ := by field_simp
      have e : 10 / σ ^ 3 * m = 10 * m / σ ^ 3 := by ring
      rw [e]
      linarith [show 10 * m / σ ^ 3 + 10 * m / σ ^ 3 = 20 * m / σ ^ 3 by ring]
    have ha0 : 0 ≤ (10 / σ ^ 2 * m) / ρ + 10 / σ ^ 3 * m := by positivity
    set P := ρ ^ 3 * (20 * m / σ ^ 3) with hP
    have hP0 : 0 ≤ P := by positivity
    have hPle : P ≤ 20 * 101 ^ 3 * Λ ^ 3 * m := by
      have hr : ρ ^ 3 ≤ (101 * Λ * σ) ^ 3 := pow_le_pow_left₀ hρ.le hρσ 3
      calc P ≤ (101 * Λ * σ) ^ 3 * (20 * m / σ ^ 3) :=
            mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 20 * 101 ^ 3 * Λ ^ 3 * m := by field_simp
    have hρ2 : ρ ^ 2 * (20 * m / σ ^ 3) ^ (2/3 : ℝ) = P ^ (2/3 : ℝ) := by
      rw [hP, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hρ.le]
      norm_num
    have hκ : 0 < 1 / (Λ * s) := by positivity
    have hY := rpow_two_thirds_mul_le hP0 hν hκ
    calc ρ ^ 2 * ((10 / σ ^ 2 * m) / ρ + 10 / σ ^ 3 * m) ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ)
        ≤ ρ ^ 2 * (20 * m / σ ^ 3) ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ) := by
          gcongr
      _ = P ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ) := by rw [hρ2]
      _ ≤ 2/3 * (1 / (Λ * s) * P) + 1/3 * (ν / (1 / (Λ * s)) ^ 2) := hY
      _ ≤ 2/3 * (1 / (Λ * s) * (20 * 101 ^ 3 * Λ ^ 3 * m)) + 1/3 * (ν / (1 / (Λ * s)) ^ 2) := by
          gcongr
      _ = 2/3 * (20 * 101 ^ 3) * (Λ ^ 2 / s * m) + 1/3 * (Λ ^ 2 / s * (s ^ 3 * ν)) := by
          field_simp
      _ ≤ 14 * 10 ^ 6 * (Λ ^ 2 / s * (m + s ^ 3 * ν)) := by
          have hA : 0 ≤ Λ ^ 2 / s * m := by positivity
          have hB : 0 ≤ Λ ^ 2 / s * (s ^ 3 * ν) := by positivity
          nlinarith
  have hT : 0 ≤ Λ ^ 2 / s * (m + s ^ 3 * ν) := by positivity
  have e : 10 ^ 20 * Λ ^ 2 / s * (m + s ^ 3 * ν) = 10 ^ 20 * (Λ ^ 2 / s * (m + s ^ 3 * ν)) := by
    ring
  rw [e]
  have h1' : Λ * ν ≤ Λ ^ 2 / s * (m + s ^ 3 * ν) := by
    have : Λ ^ 2 / s * (s ^ 3 * ν) ≤ Λ ^ 2 / s * (m + s ^ 3 * ν) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  nlinarith

/-! ## Proposition 3 -/

set_option maxHeartbeats 800000 in
/-- Proposition 3 (`BandEstimate`) from Step 1 of Section 6 (`SmoothingStep`), Step 2 at one time
(`FrozenFieldStep`), the flows of frozen fields (`FrozenFlow`) and Step 3 on one time interval
(`EnergyGrowth`). -/
theorem bandEstimate_of (hsm : SmoothingStep) (hfz : FrozenFieldStep) (hff : FrozenFlow)
    (heg : EnergyGrowth) : BandEstimate := by
  intro X M Λ J hcost hM hΛ hJ
  obtain ⟨j, hjJ, b₁, U, G, hb₁c, hb₁per, hb₁div, hDb₁c, hb₁L1, hb₁grad, hU, hUper, hUm, halign,
    hGc, hGper, hGL1, hF0, hF1⟩ := hsm X M Λ J hcost hM hΛ hJ
  refine ⟨j, hjJ, ?_⟩
  /- The scales. -/
  have hρ0 : 0 < scaleρ Λ j := scaleρ_pos hΛ j
  have hδρ : scaleδ Λ j < scaleρ Λ j := scaleδ_lt_scaleρ hΛ j
  have hδ0 : 0 < scaleδ Λ j := div_pos hρ0 (by linarith)
  have hρ8 : scaleρ Λ j ≤ 1 / 8 := scaleρ_le hΛ j
  have hρδ : scaleρ Λ j / scaleδ Λ j = Λ := scaleρ_div_scaleδ hΛ j
  have hσ0 : 0 < 160 * scaleρ Λ (j + 1) := by have := scaleρ_pos hΛ (j + 1); positivity
  have h2σ : 320 * scaleρ Λ (j + 1) ≤ scaleρ Λ j := scaleρ_succ_le hΛ j
  have hρσ : scaleρ Λ j ≤ 101 * Λ * (160 * scaleρ Λ (j + 1)) := scaleρ_le_succ hΛ j
  have hN1000 : 1000 ≤ gridN Λ j := by have := gridN_ge hΛ j; exact_mod_cast this
  have h2ρN : 2 * scaleρ Λ j * gridN Λ j = 1 := by
    have := gridN_pos hΛ j
    rw [scaleρ]; field_simp
  set ρ := scaleρ Λ j with hρdef
  set δ := scaleδ Λ j with hδdef
  set σ := 160 * scaleρ Λ (j + 1) with hσdef
  set N := gridN Λ j with hNdef
  have h2σ' : 320 * scaleρ Λ (j + 1) = 2 * σ := by rw [hσdef]; ring
  have hσρ : σ ≤ ρ := by linarith
  have hNpos : 0 < N := by omega
  have hρΛ : ρ = Λ * δ := (div_eq_iff hδ0.ne').mp hρδ
  /- `s = J^{1/6}`. -/
  set s := (J : ℝ) ^ (1/6 : ℝ) with hsdef
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs1 : 1 ≤ s := Real.one_le_rpow hJ1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hsJ : Real.sqrt J = s ^ 3 := by
    rw [hsdef, ← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]; norm_num
  /- Continuity. -/
  have hDb₁t : ∀ t, Continuous (fun z => fderiv ℝ (b₁ t) z) := fun t =>
    hDb₁c.comp (continuous_const.prodMk continuous_id)
  have hGt : ∀ t, Continuous (G t) := fun t => hGc.comp (continuous_const.prodMk continuous_id)
  have hvt : ∀ t, Continuous (X.velocity t) := fun t =>
    X.smoothVelocity.continuous.comp (continuous_const.prodMk continuous_id)
  /- The grid. -/
  set Fν : ℝ → Plane → Plane → ℝ≥0∞ := fun t y z =>
    ENNReal.ofReal (gradientSize (offPart (U t y) (fderiv ℝ (b₁ t) z))) with hFνdef
  have hFνm : Measurable (fun q : ℝ × Plane × Plane => Fν q.1 q.2.1 q.2.2) := by
    have h1 : Measurable (fun q : ℝ × Plane × Plane => U q.1 q.2.1) :=
      hUm.comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable (fun q : ℝ × Plane × Plane => fderiv ℝ (b₁ q.1) q.2.2) :=
      hDb₁c.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
    exact ENNReal.measurable_ofReal.comp (gradientSize_continuous.measurable.comp
      (offPart_continuous.measurable.comp (h1.prodMk h2)))
  have hFνper : ∀ t y z k, Fν t (y + lattice k) (z + lattice k) = Fν t y z := by
    intro t y z k
    simp only [hFνdef, hUper, fderiv_add_lattice (hb₁per t)]
  obtain ⟨ξ, hξ⟩ := exists_grid_lintegral hFνm hFνper hNpos h2ρN (80 * ρ) halign
  /- The quantities of Step 2. -/
  set DR : ℝ → ℝ := fun t => ∫ z in unitCell, gradientSize (fderiv ℝ (X.velocity t) z) with hDR
  set mR : ℝ → Fin N × Fin N → ℝ := fun t ℓ =>
    ∫ z in Metric.ball (gridPt ξ ρ ℓ) (80 * ρ), gradientSize (fderiv ℝ (b₁ t) z) with hmR
  set νR : ℝ → Fin N × Fin N → ℝ := fun t ℓ =>
    ∫ z in Metric.ball (gridPt ξ ρ ℓ) (80 * ρ),
      gradientSize (offPart (U t (gridPt ξ ρ ℓ)) (fderiv ℝ (b₁ t) z)) with hνR
  set mtR : ℝ → Fin N × Fin N → ℝ := fun t ℓ =>
    ∫ z in Metric.ball (gridPt ξ ρ ℓ) (81 * ρ), gradientSize (G t z) with hmtR
  set C : ℝ := 10 ^ 20 * Λ ^ 2 with hC
  set Hr : ℝ → ℝ := fun t => DR t / 50 +
    ∑ ℓ, (1393 * mR t ℓ + C / s * (mtR t ℓ + s ^ 3 * νR t ℓ)) with hHr
  have hDR0 : ∀ t, 0 ≤ DR t := fun t => integral_nonneg fun _ => gradientSize_nonneg _
  have hmR0 : ∀ t ℓ, 0 ≤ mR t ℓ := fun t ℓ => integral_nonneg fun _ => gradientSize_nonneg _
  have hνR0 : ∀ t ℓ, 0 ≤ νR t ℓ := fun t ℓ => integral_nonneg fun _ => gradientSize_nonneg _
  have hmtR0 : ∀ t ℓ, 0 ≤ mtR t ℓ := fun t ℓ => integral_nonneg fun _ => gradientSize_nonneg _
  have hC0 : 0 ≤ C := by positivity
  have hHr0 : ∀ t, 0 ≤ Hr t := by
    intro t
    have : 0 ≤ ∑ ℓ, (1393 * mR t ℓ + C / s * (mtR t ℓ + s ^ 3 * νR t ℓ)) :=
      Finset.sum_nonneg fun ℓ _ => by
        have := hmR0 t ℓ; have := hνR0 t ℓ; have := hmtR0 t ℓ; positivity
    have := hDR0 t
    simp only [hHr]
    positivity
  /- Measurability in time. -/
  have hDRc : Continuous DR := Concatenation.density_continuous X
  have hmRm : ∀ ℓ, Measurable (fun t => mR t ℓ) := fun ℓ =>
    ((gradientSize_continuous.comp hDb₁c).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (gridPt ξ ρ ℓ) (80 * ρ)))).measurable
  have hmtRm : ∀ ℓ, Measurable (fun t => mtR t ℓ) := fun ℓ =>
    ((gradientSize_continuous.comp hGc).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (gridPt ξ ρ ℓ) (81 * ρ)))).measurable
  have hνRm : ∀ ℓ, Measurable (fun t => νR t ℓ) := by
    intro ℓ
    have h1 : Measurable (fun q : ℝ × Plane => U q.1 (gridPt ξ ρ ℓ)) :=
      hUm.comp (measurable_fst.prodMk measurable_const)
    have h2 : Measurable (fun q : ℝ × Plane => gradientSize
        (offPart (U q.1 (gridPt ξ ρ ℓ)) (fderiv ℝ (b₁ q.1) q.2))) :=
      gradientSize_continuous.measurable.comp
        (offPart_continuous.measurable.comp (h1.prodMk hDb₁c.measurable))
    exact (h2.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (gridPt ξ ρ ℓ) (80 * ρ)))).measurable
  have hHrm : Measurable Hr := by
    refine (hDRc.measurable.div_const 50).add (Finset.measurable_sum _ fun ℓ _ => ?_)
    exact ((hmRm ℓ).const_mul 1393).add
      (((hmtRm ℓ).add ((hνRm ℓ).const_mul _)).const_mul _)
  /- The number `K` of time intervals. -/
  obtain ⟨L, hL0, hL⟩ := exists_velocity_lipschitz X
  set K : ℕ := ⌈4 * L / δ⌉₊ + 1 with hK
  have hK0 : 0 < K := Nat.succ_pos _
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hLK : L / K ≤ δ / 4 := by
    have h4 : 4 * L / δ ≤ K := by
      calc 4 * L / δ ≤ ⌈4 * L / δ⌉₊ := Nat.le_ceil _
        _ ≤ K := by rw [hK]; push_cast; linarith
    rw [div_le_iff₀ hδ0] at h4
    rw [div_le_iff₀ hKr]
    linarith
  /- The energy at time zero. -/
  have h0 : energy ρ δ (X.trajectory 0) AreaMap.id ≤ 2 := by
    have : X.trajectory 0 = id := X.initial
    rw [this]
    exact energy_id_le hδ0 hδρ hρ8
  /- One time interval. -/
  have hstep : ∀ i < K, ∀ Φ₀ : AreaMap, ∃ Φ₁ : AreaMap,
      energy ρ δ (X.trajectory (((i + 1 : ℕ) : ℝ) / K)) Φ₁ ≤
        energy ρ δ (X.trajectory ((i : ℝ) / K)) Φ₀ + ENNReal.ofReal (1 / (4 * K)) +
          ∫⁻ t in Ico ((i : ℝ) / K) (((i + 1 : ℕ) : ℝ) / K), ENNReal.ofReal (Hr t) := by
    intro i hi Φ₀
    set t₀ : ℝ := (i : ℝ) / K with ht₀
    set t₁ : ℝ := ((i + 1 : ℕ) : ℝ) / K with ht₁
    have ht01 : t₁ - t₀ = 1 / K := by rw [ht₀, ht₁]; push_cast; field_simp; ring
    have ht0 : 0 ≤ t₀ := by positivity
    have ht1 : t₁ ≤ 1 := by
      rw [ht₁, div_le_one hKr]; exact_mod_cast hi
    have hle : t₀ ≤ t₁ := by
      have : (0 : ℝ) < 1 / K := by positivity
      linarith
    /- The time `τ = s_k`. -/
    have hvol : volume (Ico t₀ t₁) = ENNReal.ofReal (1 / K) := by
      rw [Real.volume_Ico, ht01]
    obtain ⟨τ, hτI, hτ⟩ := exists_le_setLAverage (μ := volume) (s := Ico t₀ t₁)
      (f := fun t => ENNReal.ofReal (Hr t))
      (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      (ENNReal.measurable_ofReal.comp hHrm).aemeasurable
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hτI.1, hτI.2.le.trans ht1⟩
    /- Step 2 at time `τ`. -/
    set α₀ : Fin N × Fin N → ℝ := fun ℓ => 10 / σ ^ 2 * mtR τ ℓ with hα₀
    set α₁ : Fin N × Fin N → ℝ := fun ℓ => 10 / σ ^ 3 * mtR τ ℓ with hα₁
    have hsub : ∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ),
        ∫ y in Metric.ball x (320 * scaleρ Λ (j + 1)), gradientSize (G τ y) ≤ mtR τ ℓ := by
      intro ℓ x hx
      rw [h2σ']
      apply setIntegral_mono_set
      · exact ((gradientSize_continuous.comp (hGt τ)).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
      · exact ae_of_all _ fun _ => gradientSize_nonneg _
      · refine LE.le.eventuallyLE ?_
        intro z hz
        rw [Metric.mem_ball] at hz hx ⊢
        calc dist z (gridPt ξ ρ ℓ) ≤ dist z x + dist x (gridPt ξ ρ ℓ) := dist_triangle _ _ _
          _ < 2 * σ + 80 * ρ := add_lt_add hz hx
          _ ≤ 81 * ρ := by linarith
    have hα₀b : ∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ),
        gradientSize (fderiv ℝ (b₁ τ) x) ≤ α₀ ℓ := fun ℓ x hx =>
      (hF0 τ x).trans (mul_le_mul_of_nonneg_left (hsub ℓ x hx) (by positivity))
    have hα₁b : ∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ),
        ‖fderiv ℝ (fderiv ℝ (b₁ τ)) x‖ ≤ α₁ ℓ := fun ℓ x hx =>
      (hF1 τ x).trans (mul_le_mul_of_nonneg_left (hsub ℓ x hx) (by positivity))
    obtain ⟨w, Sh, hwc, hwper, hwdiv, hwL1, hSp, hSm, hSper, hSavg⟩ :=
      hfz (b₁ τ) N ρ ξ (fun ℓ => U τ (gridPt ξ ρ ℓ)) (mR τ) (νR τ) α₀ α₁ hN1000 h2ρN (hb₁c τ)
        (hb₁per τ) (hb₁div τ hτ01) (fun ℓ => hU τ hτ01 _) (fun ℓ => le_rfl) (fun ℓ => le_rfl)
        hα₀b hα₁b
    /- The growth of the energy on `[t₀, t₁]`. -/
    set S : ℝ := ∑ ℓ, (νR τ ℓ + ρ * Real.sqrt (νR τ ℓ * α₀ ℓ)) with hS
    set A : ℝ := 1 / 4 + DR τ / 50 + 10 ^ 8 * Λ * S with hA
    set B : ℝ := ∑ ℓ, (1393 * mR τ ℓ +
      10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2/3 : ℝ) * νR τ ℓ ^ (1/3 : ℝ)) with hB
    have hα₀0 : ∀ ℓ, 0 ≤ α₀ ℓ := fun ℓ => by have := hmtR0 τ ℓ; positivity
    have hα₁0 : ∀ ℓ, 0 ≤ α₁ ℓ := fun ℓ => by have := hmtR0 τ ℓ; positivity
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ _ => by have := hνR0 τ ℓ; positivity
    have hA0 : 0 ≤ A := by have := hDR0 τ; positivity
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun ℓ _ => by
      have := hmR0 τ ℓ; have := hνR0 τ ℓ; have := hα₀0 ℓ; have := hα₁0 ℓ; positivity
    have hAbound : ∀ t ∈ Ioo t₀ t₁, ENNReal.ofReal (1 / δ) *
        ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ ≤ ENNReal.ofReal A := by
      intro t ht
      have ht01' : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans ht.1.le, ht.2.le.trans ht1⟩
      have htτ : |t - τ| ≤ 1 / K := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hτI.1, hτI.2]
      have h1 : ∀ z, ‖X.velocity t z - X.velocity τ z‖ₑ ≤ ENNReal.ofReal (δ / 4) := by
        intro z
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        calc ‖X.velocity t z - X.velocity τ z‖ ≤ L * |t - τ| := hL t ht01' τ hτ01 z
          _ ≤ L * (1 / K) := mul_le_mul_of_nonneg_left htτ hL0
          _ = L / K := by ring
          _ ≤ δ / 4 := hLK
      have htri : ∀ z, ‖X.velocity t z - w z‖ₑ ≤ ENNReal.ofReal (δ / 4) +
          (‖X.velocity τ z - b₁ τ z‖ₑ + ‖b₁ τ z - w z‖ₑ) := by
        intro z
        calc ‖X.velocity t z - w z‖ₑ = ‖(X.velocity t z - X.velocity τ z) +
              ((X.velocity τ z - b₁ τ z) + (b₁ τ z - w z))‖ₑ := by congr 1; abel
          _ ≤ ‖X.velocity t z - X.velocity τ z‖ₑ +
              (‖X.velocity τ z - b₁ τ z‖ₑ + ‖b₁ τ z - w z‖ₑ) :=
            (enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _))
          _ ≤ _ := add_le_add (h1 z) le_rfl
      have hmeas : Measurable (fun z => ‖X.velocity τ z - b₁ τ z‖ₑ) :=
        (((hvt τ).sub (hb₁c τ).continuous).enorm).measurable
      have hint : ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ ≤
          ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 50 * DR τ) +
            ENNReal.ofReal (10 ^ 8 * ρ * S)) := by
        calc ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ
            ≤ ∫⁻ z in unitCell, (ENNReal.ofReal (δ / 4) +
                (‖X.velocity τ z - b₁ τ z‖ₑ + ‖b₁ τ z - w z‖ₑ)) := lintegral_mono htri
          _ = ENNReal.ofReal (δ / 4) + ((∫⁻ z in unitCell, ‖X.velocity τ z - b₁ τ z‖ₑ) +
                ∫⁻ z in unitCell, ‖b₁ τ z - w z‖ₑ) := by
              rw [lintegral_add_left measurable_const, lintegral_add_left hmeas,
                setLIntegral_const, volume_unitCell, mul_one]
          _ ≤ _ := by
              gcongr
              exact hb₁L1 τ hτ01
      calc ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ
          ≤ ENNReal.ofReal (1 / δ) * (ENNReal.ofReal (δ / 4) +
              (ENNReal.ofReal (δ / 50 * DR τ) + ENNReal.ofReal (10 ^ 8 * ρ * S))) := by
            gcongr
        _ = ENNReal.ofReal (1 / δ * (δ / 4 + (δ / 50 * DR τ + 10 ^ 8 * ρ * S))) := by
            have := hDR0 τ
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal A := by
            congr 1
            rw [hA, hρΛ]
            field_simp
            ring
    obtain ⟨Φ₁, hΦ₁⟩ := interval_step hff heg X hδ0 hδρ hρ8 ht0 hle ht1 hwc hwper hwdiv hSp hSm
      hSper hA0 hB0 hAbound hSavg Φ₀
    refine ⟨Φ₁, hΦ₁.trans ((add_le_add le_rfl ?_).trans (add_assoc _ _ _).symm.le)⟩
    /- `A + B ≤ 1/4 + H(τ)`. -/
    have key : ∀ ℓ, 10 ^ 8 * Λ * (νR τ ℓ + ρ * Real.sqrt (νR τ ℓ * α₀ ℓ)) +
        10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2/3 : ℝ) * νR τ ℓ ^ (1/3 : ℝ) ≤
        C / s * (mtR τ ℓ + s ^ 3 * νR τ ℓ) := fun ℓ =>
      error_le hΛ.le hσ0 hσρ hρσ hs1 (hmtR0 τ ℓ) (hνR0 τ ℓ)
    have e1 : 10 ^ 8 * Λ * S + B = ∑ ℓ, (1393 * mR τ ℓ +
        (10 ^ 8 * Λ * (νR τ ℓ + ρ * Real.sqrt (νR τ ℓ * α₀ ℓ)) +
          10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2/3 : ℝ) * νR τ ℓ ^ (1/3 : ℝ))) := by
      rw [hS, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    have hAB : A + B ≤ 1 / 4 + Hr τ := by
      have e2 : A + B = 1 / 4 + DR τ / 50 + (10 ^ 8 * Λ * S + B) := by rw [hA]; ring
      rw [e2, e1]
      have : ∑ ℓ, (1393 * mR τ ℓ +
          (10 ^ 8 * Λ * (νR τ ℓ + ρ * Real.sqrt (νR τ ℓ * α₀ ℓ)) +
            10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2/3 : ℝ) * νR τ ℓ ^ (1/3 : ℝ))) ≤
          ∑ ℓ, (1393 * mR τ ℓ + C / s * (mtR τ ℓ + s ^ 3 * νR τ ℓ)) :=
        Finset.sum_le_sum fun ℓ _ => by linarith [key ℓ]
      simp only [hHr]
      linarith
    have hτ' : ENNReal.ofReal (1 / K) * ENNReal.ofReal (Hr τ) ≤
        ∫⁻ t in Ico t₀ t₁, ENNReal.ofReal (Hr t) := by
      have h := hτ
      rw [setLAverage_eq, hvol] at h
      calc ENNReal.ofReal (1 / K) * ENNReal.ofReal (Hr τ)
          ≤ ENNReal.ofReal (1 / K) * ((ENNReal.ofReal (1 / K))⁻¹ *
              ∫⁻ t in Ico t₀ t₁, ENNReal.ofReal (Hr t)) := by
            gcongr
            rw [ENNReal.div_eq_inv_mul] at h
            exact h
        _ = ∫⁻ t in Ico t₀ t₁, ENNReal.ofReal (Hr t) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
    calc ENNReal.ofReal ((t₁ - t₀) * (A + B))
        ≤ ENNReal.ofReal (1 / (4 * K) + 1 / K * Hr τ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [ht01]
          calc 1 / K * (A + B) ≤ 1 / K * (1 / 4 + Hr τ) :=
                mul_le_mul_of_nonneg_left hAB (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (1 / (4 * K)) + ENNReal.ofReal (1 / K) * ENNReal.ofReal (Hr τ) := by
          have := hHr0 τ
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := add_le_add le_rfl hτ'
  /- Step 4. -/
  obtain ⟨Φ, hΦ⟩ := energy_chain X hK0 (fun t => ENNReal.ofReal (Hr t)) h0 hstep
  refine ⟨Φ, hΦ.trans ?_⟩
  /- The cost bounds `∫₀¹ ‖D b(t)‖_{L¹}`. -/
  have hDint : ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (DR t) ≤ ENNReal.ofReal M := by
    calc ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (DR t)
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (DR t) := lintegral_mono_set Ico_subset_Icc_self
      _ = ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, DR t) :=
          (ofReal_integral_eq_lintegral_ofReal (hDRc.integrableOn_Icc)
            (ae_of_all _ hDR0)).symm
      _ = ENNReal.ofReal (cost X) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          rfl
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hcost
  have hm : ∫⁻ t in Ico (0 : ℝ) 1, ∑ ℓ, ENNReal.ofReal (mR t ℓ) ≤
      ENNReal.ofReal 5300 * ENNReal.ofReal M :=
    lintegral_sum_ball_le (f := fun t z => gradientSize (fderiv ℝ (b₁ t) z))
      (gradientSize_continuous.comp hDb₁c) (fun _ _ => gradientSize_nonneg _)
      (fun t z k => by simp only [fderiv_add_lattice (hb₁per t)]) hN1000 h2ρN ξ (by positivity)
      (by linarith) (overlap_le hρ0 (by norm_num) (by norm_num)) hDRc.measurable
      (fun t ht => hb₁grad t ht) hDint
  have hmt : ∫⁻ t in Ico (0 : ℝ) 1, ∑ ℓ, ENNReal.ofReal (mtR t ℓ) ≤
      ENNReal.ofReal 5400 * ENNReal.ofReal M :=
    lintegral_sum_ball_le (f := fun t z => gradientSize (G t z))
      (gradientSize_continuous.comp hGc) (fun _ _ => gradientSize_nonneg _)
      (fun t z k => by simp only [hGper]) hN1000 h2ρN ξ (by positivity)
      (by linarith) (overlap_le hρ0 (by norm_num) (by norm_num)) hDRc.measurable
      (fun t ht => hGL1 t ht) hDint
  have hν : ∫⁻ t in Ico (0 : ℝ) 1, ∑ ℓ, ENNReal.ofReal (νR t ℓ) ≤
      ENNReal.ofReal (2.5e5 * M / s ^ 3) := by
    rw [lintegral_finsetSum (f := fun ℓ t => ENNReal.ofReal (νR t ℓ)) _
      fun ℓ _ => ENNReal.measurable_ofReal.comp (hνRm ℓ)]
    calc ∑ ℓ, ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (νR t ℓ)
        ≤ ∑ ℓ : Fin N × Fin N, ∫⁻ t in Icc (0 : ℝ) 1,
            ∫⁻ z in Metric.ball (gridPt ξ ρ ℓ) (80 * ρ), Fν t (gridPt ξ ρ ℓ) z := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          refine (lintegral_mono_set Ico_subset_Icc_self).trans (le_of_eq ?_)
          refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          exact ofReal_integral_ball (gradientSize_continuous.comp
            (offPart_continuous.comp (continuous_const.prodMk (hDb₁t t))))
            (fun _ => gradientSize_nonneg _) _ _
      _ ≤ ENNReal.ofReal (1 / (4 * ρ ^ 2)) * ENNReal.ofReal (10 ^ 6 * ρ ^ 2 * M / √J) := hξ
      _ = ENNReal.ofReal (2.5e5 * M / s ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), hsJ]
          congr 1
          field_simp
          ring
  /- The integral of `H`. -/
  have hHsplit : ∀ t, ENNReal.ofReal (Hr t) = ENNReal.ofReal (1 / 50) * ENNReal.ofReal (DR t) +
      (ENNReal.ofReal 1393 * ∑ ℓ, ENNReal.ofReal (mR t ℓ) +
        (ENNReal.ofReal (C / s) * ∑ ℓ, ENNReal.ofReal (mtR t ℓ) +
          ENNReal.ofReal (C / s * s ^ 3) * ∑ ℓ, ENNReal.ofReal (νR t ℓ))) := by
    intro t
    have e : Hr t = 1 / 50 * DR t + (1393 * ∑ ℓ, mR t ℓ +
        (C / s * ∑ ℓ, mtR t ℓ + C / s * s ^ 3 * ∑ ℓ, νR t ℓ)) := by
      simp only [hHr, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [div_eq_inv_mul, ← one_div]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    have h1 := hDR0 t
    have h2 : 0 ≤ ∑ ℓ, mR t ℓ := Finset.sum_nonneg fun ℓ _ => hmR0 t ℓ
    have h3 : 0 ≤ ∑ ℓ, mtR t ℓ := Finset.sum_nonneg fun ℓ _ => hmtR0 t ℓ
    have h4 : 0 ≤ ∑ ℓ, νR t ℓ := Finset.sum_nonneg fun ℓ _ => hνR0 t ℓ
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun ℓ _ => hmR0 t ℓ,
      ENNReal.ofReal_sum_of_nonneg fun ℓ _ => hmtR0 t ℓ,
      ENNReal.ofReal_sum_of_nonneg fun ℓ _ => hνR0 t ℓ]
  have hmeasS : ∀ (f : ℝ → Fin N × Fin N → ℝ), (∀ ℓ, Measurable fun t => f t ℓ) →
      Measurable fun t => ∑ ℓ, ENNReal.ofReal (f t ℓ) := fun f hf =>
    Finset.measurable_sum _ fun ℓ _ => ENNReal.measurable_ofReal.comp (hf ℓ)
  have hHint : ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (Hr t) ≤
      ENNReal.ofReal (1 / 50) * ENNReal.ofReal M +
        (ENNReal.ofReal 1393 * (ENNReal.ofReal 5300 * ENNReal.ofReal M) +
          (ENNReal.ofReal (C / s) * (ENNReal.ofReal 5400 * ENNReal.ofReal M) +
            ENNReal.ofReal (C / s * s ^ 3) * ENNReal.ofReal (2.5e5 * M / s ^ 3))) := by
    simp_rw [hHsplit]
    have m1 : Measurable fun t => ENNReal.ofReal (DR t) :=
      ENNReal.measurable_ofReal.comp hDRc.measurable
    have m2 := hmeasS mR hmRm
    have m3 := hmeasS mtR hmtRm
    have m4 := hmeasS νR hνRm
    rw [lintegral_add_left (m1.const_mul _), lintegral_add_left (m2.const_mul _),
      lintegral_add_left (m3.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
      lintegral_const_mul _ m3, lintegral_const_mul _ m4]
    gcongr
  refine (add_le_add le_rfl hHint).trans (le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal
    (show 2 + 1 / 4 + (1 / 50 * M + (1393 * (5300 * M) + (C / s * (5400 * M) +
      C / s * s ^ 3 * (2.5e5 * M / s ^ 3)))) ≤ 3 + 8e6 * M + errConst * Λ ^ 2 * M / s from ?_)))
  · have hMs : 0 ≤ 2.5e5 * M / s ^ 3 := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_mul (show 0 ≤ C / s by positivity)]
  · have hT : 0 ≤ Λ ^ 2 * M / s := by positivity
    have e1 : C / s * (5400 * M) = 5.4e23 * (Λ ^ 2 * M / s) := by rw [hC]; ring
    have e2 : C / s * s ^ 3 * (2.5e5 * M / s ^ 3) = 2.5e25 * (Λ ^ 2 * M / s) := by
      rw [hC]; field_simp; ring
    have e3 : errConst * Λ ^ 2 * M / s = 1e40 * (Λ ^ 2 * M / s) := by
      unfold errConst; ring
    rw [e1, e2, e3]
    nlinarith

end Bressan.DoubleLog
