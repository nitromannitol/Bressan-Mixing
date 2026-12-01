import Superexponential.Smoothing.SpeedFlows

/-! # Running flows with disjoint supports at the same time

If the velocity of a flow vanishes off an open set `U`, its trajectories fix every point off `U`,
and its maps at times in `[0,1]` are injective, then they also map `U` into itself. Two such flows
with disjoint sets run at the same time: the sum of the velocities has the composition of the
trajectories as its flow. Its cost is at most the sum of the costs, and its speed at each time is
the larger of the two speeds. This is the concurrency step of the paper on Conjecture 2 (Section 2,
Steps 1 and 2).

Adapted from `lean/Bressan/SpeedConcurrent.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Superexponential.Smoothing.Speed

/-- The velocity of `X` vanishes off the open set `U`, its trajectories fix every point off `U` at
every time, and its maps at times in `[0,1]` are injective. -/
structure Localized (X : IncompressibleFlow) (U : Set Plane) : Prop where
  isOpen : IsOpen U
  velocity_zero : ∀ t, ∀ p ∉ U, X.velocity t p = 0
  fixes : ∀ t, ∀ p ∉ U, X.trajectory t p = p
  injective : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (X.trajectory t)

/-- An injective map that fixes every point off a set maps the set into itself. -/
theorem mapsTo_of_fixes {f : Plane → Plane} {U : Set Plane} (fixes : ∀ p ∉ U, f p = p)
    (inj : Function.Injective f) : MapsTo f U U := by
  intro p hp
  by_contra hn
  have h : f p = p := inj (fixes (f p) hn)
  rw [h] at hn
  exact hn hp

/-- At times in `[0,1]` the maps of a flow localized in `U` map `U` into itself. -/
theorem Localized.mapsTo {X : IncompressibleFlow} {U : Set Plane} (h : Localized X U) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : MapsTo (X.trajectory t) U U :=
  mapsTo_of_fixes (h.fixes t) (h.injective t ht)

/-- At times in `[0,1]` a point lies in `U` if and only if its image does. -/
theorem Localized.mem_iff {X : IncompressibleFlow} {U : Set Plane} (h : Localized X U) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (p : Plane) : X.trajectory t p ∈ U ↔ p ∈ U := by
  constructor
  · intro hp
    by_contra hn
    rw [h.fixes t p hn] at hp
    exact hn hp
  · exact fun hp => h.mapsTo ht hp

/-- The trajectories of a flow are continuous in time. -/
theorem continuous_trajectory (X : IncompressibleFlow) (p : Plane) :
    Continuous (fun s => X.trajectory s p) :=
  X.smoothTrajectory.continuous.comp (continuous_id.prodMk continuous_const)

/-- A point of `U` stays in `U` at all times close to a time in `[0,1]`. -/
theorem Localized.eventually_mem {X : IncompressibleFlow} {U : Set Plane} (h : Localized X U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {p : Plane} (hp : p ∈ U) :
    ∀ᶠ s in 𝓝 t, X.trajectory s p ∈ U :=
  (continuous_trajectory X p).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds (h.mapsTo ht hp))

/-- A flow localized in `U` is localized in every larger open set. -/
theorem Localized.mono {X : IncompressibleFlow} {U U' : Set Plane} (h : Localized X U)
    (hU : U ⊆ U') (hU' : IsOpen U') : Localized X U' where
  isOpen := hU'
  velocity_zero t p hp := h.velocity_zero t p (fun h' => hp (hU h'))
  fixes t p hp := h.fixes t p (fun h' => hp (hU h'))
  injective := h.injective

/-- The stationary flow is localized in every open set. -/
theorem stationary_localized {U : Set Plane} (hU : IsOpen U) :
    Localized Concatenation.stationary U where
  isOpen := hU
  velocity_zero _ _ _ := rfl
  fixes _ _ _ := rfl
  injective _ _ := Function.injective_id

/-- Two flows localized in the same set run one after the other are localized in that set. -/
theorem Localized.append {X Y : IncompressibleFlow} {U : Set Plane} (hX : Localized X U)
    (hY : Localized Y U) : Localized (Concatenation.append X Y) U where
  isOpen := hX.isOpen
  velocity_zero t p hp := by
    change deriv Concatenation.first t • X.velocity (Concatenation.first t) p +
      deriv Concatenation.second t • Y.velocity (Concatenation.second t) p = 0
    rw [hX.velocity_zero _ p hp, hY.velocity_zero _ p hp, smul_zero, smul_zero, add_zero]
  fixes t p hp := by
    change Y.trajectory (Concatenation.second t) (X.trajectory (Concatenation.first t) p) = p
    rw [hX.fixes _ p hp, hY.fixes _ p hp]
  injective t _ :=
    (hY.injective _ (Concatenation.second_range t)).comp
      (hX.injective _ (Concatenation.first_range t))

/-- A finite list of flows localized in the same open set, run one after the other, is localized
in that set. -/
theorem Localized.run {U : Set Plane} (hU : IsOpen U) :
    ∀ word : List IncompressibleFlow, (∀ X ∈ word, Localized X U) →
      Localized (Concatenation.run word) U
  | [], _ => stationary_localized hU
  | X :: word, h =>
      (h X List.mem_cons_self).append (Localized.run hU word (fun Y hY => h Y (List.mem_cons_of_mem _ hY)))

/-- The Frobenius norm satisfies the triangle inequality. -/
theorem gradientSize_add_le (A B : Plane →L[ℝ] Plane) :
    gradientSize (A + B) ≤ gradientSize A + gradientSize B := by
  let e : Fin 2 → Plane := fun i => EuclideanSpace.single i (1:ℝ)
  let col : (Plane →L[ℝ] Plane) → PiLp 2 (fun _ : Fin 2 => Plane) :=
    fun L => WithLp.toLp 2 (fun i => L (e i))
  have eq (L : Plane →L[ℝ] Plane) : gradientSize L = ‖col L‖ := by
    rw [PiLp.norm_eq_of_L2]; rfl
  have sum : col (A + B) = col A + col B := rfl
  rw [eq, eq, eq, sum]
  exact norm_add_le _ _

/-- The spatial differential of a velocity field is continuous at each time. -/
theorem continuous_gradientSize (X : IncompressibleFlow) (t : ℝ) :
    Continuous (fun p => gradientSize (fderiv ℝ (X.velocity t) p)) :=
  Concatenation.gradientSize_cont.comp
    ((X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => (t, p)))).continuous_fderiv (by decide))

/-- The unit cell lies in the closed ball of radius two about the origin. -/
theorem unitCell_subset_closedBall : unitCell ⊆ Metric.closedBall (0:Plane) 2 := by
  intro p hp
  have h0 := hp 0
  have h1 := hp 1
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sqrt_le_left (by norm_num)]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- A continuous function is integrable on the unit cell. -/
theorem integrableOn_unitCell {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f unitCell :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) 2)).mono_set
    unitCell_subset_closedBall

/-- The flow of the sum of the velocities of two localized flows with disjoint sets. -/
def concurrentFlow (X Y : IncompressibleFlow) {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) : IncompressibleFlow where
  velocity t p := X.velocity t p + Y.velocity t p
  trajectory t p := X.trajectory t (Y.trajectory t p)
  smoothVelocity := X.smoothVelocity.add Y.smoothVelocity
  smoothTrajectory := X.smoothTrajectory.comp (contDiff_fst.prodMk Y.smoothTrajectory)
  periodic t p k := by
    rw [X.periodic, Y.periodic]
  equivariant t p k := by
    rw [Y.equivariant, X.equivariant]
  initial := by
    funext p
    change X.trajectory 0 (Y.trajectory 0 p) = p
    rw [X.initial, Y.initial]; rfl
  solves t ht p := by
    by_cases hp : p ∈ V
    · have ev : (fun s => X.trajectory s (Y.trajectory s p)) =ᶠ[𝓝 t]
          (fun s => Y.trajectory s p) := by
        filter_upwards [hY.eventually_mem ht hp] with s hs
        exact hX.fixes s _ (Set.disjoint_right.mp hUV hs)
      have qU : Y.trajectory t p ∉ U := Set.disjoint_right.mp hUV (hY.mapsTo ht hp)
      rw [hX.fixes t _ qU, hX.velocity_zero t _ qU, zero_add]
      exact (Y.solves t ht p).congr_of_eventuallyEq ev
    · have fix : ∀ s, Y.trajectory s p = p := fun s => hY.fixes s p hp
      have q : X.trajectory t p ∉ V := by
        by_cases hpU : p ∈ U
        · exact Set.disjoint_left.mp hUV (hX.mapsTo ht hpU)
        · rw [hX.fixes t p hpU]; exact hp
      simp only [fix]
      rw [hY.velocity_zero t _ q, add_zero]
      exact X.solves t ht p
  jacobian t ht p := by
    have h := ((Concatenation.smooth_at_time X t).differentiable (by decide)
      (Y.trajectory t p)).hasFDerivAt.comp p
      ((Concatenation.smooth_at_time Y t).differentiable (by decide) p).hasFDerivAt
    change (fderiv ℝ (X.trajectory t ∘ Y.trajectory t) p).toLinearMap.det = 1
    rw [h.fderiv]
    change LinearMap.det ((fderiv ℝ (X.trajectory t) (Y.trajectory t p)).toLinearMap.comp
      (fderiv ℝ (Y.trajectory t) p).toLinearMap) = 1
    rw [LinearMap.det_comp, X.jacobian t ht, Y.jacobian t ht, one_mul]
  preservesArea t ht := (X.preservesArea t ht).comp (Y.preservesArea t ht)

/-- The flow of the sum of the velocities is localized in the union of the two sets. -/
theorem concurrentFlow_localized (X Y : IncompressibleFlow) {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) :
    Localized (concurrentFlow X Y hX hY hUV) (U ∪ V) where
  isOpen := hX.isOpen.union hY.isOpen
  velocity_zero t p hp := by
    change X.velocity t p + Y.velocity t p = 0
    rw [hX.velocity_zero t p (fun h => hp (Or.inl h)), hY.velocity_zero t p (fun h => hp (Or.inr h)),
      add_zero]
  fixes t p hp := by
    change X.trajectory t (Y.trajectory t p) = p
    rw [hY.fixes t p (fun h => hp (Or.inr h)), hX.fixes t p (fun h => hp (Or.inl h))]
  injective t ht := (hX.injective t ht).comp (hY.injective t ht)

/-- The cost of the flow of the sum of the velocities is at most the sum of the costs. -/
theorem concurrentFlow_cost (X Y : IncompressibleFlow) {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) :
    cost (concurrentFlow X Y hX hY hUV) ≤ cost X + cost Y := by
  let Z := concurrentFlow X Y hX hY hUV
  have hi (W : IncompressibleFlow) :
      IntervalIntegrable (fun t => ∫ p in unitCell, gradientSize (fderiv ℝ (W.velocity t) p))
        volume 0 1 :=
    (Concatenation.density_continuous W).intervalIntegrable 0 1
  unfold cost
  rw [← intervalIntegral.integral_add (hi X) (hi Y)]
  apply intervalIntegral.integral_mono_on zero_le_one (hi Z) ((hi X).add (hi Y))
  intro t _
  have dX : Differentiable ℝ (X.velocity t) :=
    (X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => (t, p)))).differentiable (by decide)
  have dY : Differentiable ℝ (Y.velocity t) :=
    (Y.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => (t, p)))).differentiable (by decide)
  have split (p : Plane) : fderiv ℝ (Z.velocity t) p =
      fderiv ℝ (X.velocity t) p + fderiv ℝ (Y.velocity t) p :=
    fderiv_add (dX p) (dY p)
  rw [← integral_add (integrableOn_unitCell (continuous_gradientSize X t))
    (integrableOn_unitCell (continuous_gradientSize Y t))]
  apply integral_mono (integrableOn_unitCell (continuous_gradientSize Z t))
    ((integrableOn_unitCell (continuous_gradientSize X t)).add
      (integrableOn_unitCell (continuous_gradientSize Y t)))
  intro p
  change gradientSize (fderiv ℝ (Z.velocity t) p) ≤ _
  rw [split]
  exact gradientSize_add_le _ _

/-- Two localized flows with disjoint sets run at the same time. -/
theorem concurrent (X Y : IncompressibleFlow) {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) :
    ∃ Z : IncompressibleFlow, Localized Z (U ∪ V) ∧
      (∀ t p, Z.velocity t p = X.velocity t p + Y.velocity t p) ∧
      (∀ p, Z.trajectory 1 p = X.trajectory 1 (Y.trajectory 1 p)) ∧
      cost Z ≤ cost X + cost Y :=
  ⟨concurrentFlow X Y hX hY hUV, concurrentFlow_localized X Y hX hY hUV, fun _ _ => rfl,
    fun _ => rfl, concurrentFlow_cost X Y hX hY hUV⟩

/-- At every point at least one of two localized velocities with disjoint sets vanishes, so the
speed of their sum is bounded by every common bound of their speeds. -/
theorem speed_sum {X Y : IncompressibleFlow} {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) {σ : ℝ → ℝ} (sX : SpeedBound X σ)
    (sY : SpeedBound Y σ) : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖X.velocity t p + Y.velocity t p‖ ≤ σ t := by
  intro t ht p
  by_cases hp : p ∈ U
  · have : p ∉ V := Set.disjoint_left.mp hUV hp
    rw [hY.velocity_zero t p this, add_zero]
    exact sX t ht p
  · rw [hX.velocity_zero t p hp, zero_add]
    exact sY t ht p

/-- The speed of two localized flows with disjoint sets run at the same time is bounded by every
common bound of their speeds. -/
theorem concurrentFlow_speed {X Y : IncompressibleFlow} {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) {σ : ℝ → ℝ} (sX : SpeedBound X σ)
    (sY : SpeedBound Y σ) : SpeedBound (concurrentFlow X Y hX hY hUV) σ :=
  speed_sum hX hY hUV sX sY

end Superexponential.Smoothing.Speed
