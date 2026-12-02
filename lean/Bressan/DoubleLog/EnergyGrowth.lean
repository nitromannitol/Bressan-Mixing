import Bressan.DoubleLog.Steps
import Bressan.DoubleLog.Mixing
import Bressan.DoubleLog.Theorem

/-! # Growth of the energy of moving disks (Step 3 of Section 6)

This file proves `energy_growth : EnergyGrowth`, Step 3 of Section 6 of the paper on one time
interval, and the reusable facts behind it.

* `AreaMap.toHomeomorph`: an `AreaMap` is a homeomorphism (its displacement is bounded, so it is
  proper, hence closed).
* `lintegral_perSet_inter_cell`, `AreaMap.lintegral_comp_unitCell`, `lintegral_ball_le_cell`:
  integrals of periodic functions over the cell, over a disk, and change of variables `z = Φ u`.
* `AreaMap.volume_centers`: for each `z`, the set of `c` in the cell with `z ∈ Φ(B_ρ(c))` has area
  `πρ²`. `AreaMap.le_of_ball_subset`: a disk inside `Φ(B_ρ(c))` has radius at most `ρ`.
  `AreaMap.exists_closest`: closest points outside the moving disk exist.
* `measurableSet_moving`: the set `{(t, z, c) | z ∈ Ψ t (B_ρ(c))}` is measurable (Lusin-Souslin).
* `phiT_deriv_eq`, `ofReal_phiT_deriv_le`: the derivative bound (19) of the paper.
* `gapT_lipschitzOn`, `phiT_lipschitzOn`, `ofReal_sub_le_lintegral`: `r_t` and `φ` are Lipschitz in
  time, and `φ(t₁) - φ(t₀) ≤ ∫ φ'` (Rademacher and the fundamental theorem of calculus for
  absolutely continuous functions).
* `lintegral_cell_stepIntegrand`: for fixed `t`, the integral over `c` and `u` in the cell of the
  bound (19): the change of variables `z = X_t u` and the area `πρ²` of the centers.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Bressan.DoubleLog

open Bressan

/-! ## Integrals of periodic functions over the cell -/

/-- The integral over a set `A` of a periodic function is the integral over the cell of the
periodization, when `A` injects into the torus. -/
lemma lintegral_perSet_inter_cell {A : Set Plane} (hA : MeasurableSet A) (hno : NoTranslates A)
    {F : Plane → ℝ≥0∞} (hF : ∀ p k, F (p + lattice k) = F p) :
    ∫⁻ y in A, F y = ∫⁻ y in perSet A ∩ unitCell, F y := by
  have hcell : MeasurableSet unitCell := TorusArea.unitCell_measurable
  have hU : A = ⋃ k : Fin 2 → ℤ, A ∩ cellIndex ⁻¹' {k} := by
    ext y; simp
  have h1 : ∫⁻ y in A, F y = ∑' k : Fin 2 → ℤ, ∫⁻ y in A ∩ cellIndex ⁻¹' {k}, F y := by
    conv_lhs => rw [hU]
    refine lintegral_iUnion (fun k => hA.inter (measurableSet_cellIndex k)) ?_ _
    intro k l hkl
    refine Set.disjoint_left.2 fun y hk hl => hkl ?_
    exact (hk.2 : cellIndex y = k).symm.trans hl.2
  have h2 : ∀ k, ∫⁻ y in A ∩ cellIndex ⁻¹' {k}, F y = ∫⁻ y in shift k A ∩ unitCell, F y := by
    intro k
    have hme : MeasurableEmbedding (fun y : Plane => y + lattice k) :=
      (Homeomorph.addRight (lattice k)).measurableEmbedding
    have hmp : MeasurePreserving (fun y : Plane => y + lattice k) volume volume :=
      measurePreserving_add_right volume (lattice k)
    have hpre : (fun y : Plane => y + lattice k) ⁻¹' (A ∩ cellIndex ⁻¹' {k}) =
        shift k A ∩ unitCell := by
      ext y
      simp only [shift, mem_inter_iff, mem_preimage, mem_singleton_iff, cellIndex_add]
      rw [← cellIndex_eq_zero_iff]
      simp
    rw [← hmp.setLIntegral_comp_preimage_emb hme, hpre]
    refine setLIntegral_congr_fun ((measurable_shift k hA).inter hcell) (fun y _ => ?_)
    exact (hF y k).symm ▸ rfl
  have h3 : ∫⁻ y in perSet A ∩ unitCell, F y = ∑' k : Fin 2 → ℤ, ∫⁻ y in shift k A ∩ unitCell, F y := by
    have : perSet A ∩ unitCell = ⋃ k, shift k A ∩ unitCell := by
      simp only [perSet, iUnion_inter]
    rw [this]
    refine lintegral_iUnion (fun k => (measurable_shift k hA).inter hcell) ?_ _
    intro k l hkl
    refine Set.disjoint_left.2 fun y hk hl => ?_
    have h1 : y + lattice k ∈ A := hk.1
    have h2 : y + lattice l ∈ A := hl.1
    refine hno _ h1 (l - k) (sub_ne_zero.2 (Ne.symm hkl)) ?_
    rwa [lattice_sub, add_assoc, add_sub_cancel]
  rw [h1, h3]
  exact tsum_congr h2

/-! ## Area-preserving maps are homeomorphisms -/

namespace AreaMap

variable (Φ : AreaMap)

/-- The displacement `Φ p - p` of an `AreaMap` is bounded. -/
lemma exists_bound_sub : ∃ B, ∀ p, ‖Φ.toFun p - p‖ ≤ B :=
  exists_bound_of_periodic (g := fun p => Φ.toFun p - p) (Φ.continuous.sub continuous_id)
    (fun p k => by simp [Φ.equivariant])

lemma isProperMap : IsProperMap Φ.toFun := by
  obtain ⟨B, hB⟩ := Φ.exists_bound_sub
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨Φ.continuous, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  refine tendsto_norm_atTop_iff_cobounded.mp ?_
  refine tendsto_atTop_mono (fun p => ?_)
    ((tendsto_norm_cobounded_atTop (E := Plane)).atTop_add (tendsto_const_nhds (x := -B)))
  have := hB p
  have h2 : ‖p‖ ≤ ‖Φ.toFun p‖ + ‖Φ.toFun p - p‖ := by
    calc ‖p‖ = ‖Φ.toFun p - (Φ.toFun p - p)‖ := by simp
      _ ≤ ‖Φ.toFun p‖ + ‖Φ.toFun p - p‖ := norm_sub_le _ _
  linarith

lemma isClosedMap : IsClosedMap Φ.toFun := Φ.isProperMap.isClosedMap

/-- An `AreaMap` as a homeomorphism of the plane. -/
def toHomeomorph : Plane ≃ₜ Plane :=
  (Equiv.ofBijective Φ.toFun Φ.bijective).toHomeomorphOfContinuousClosed Φ.continuous Φ.isClosedMap

@[simp] lemma toHomeomorph_apply (p : Plane) : Φ.toHomeomorph p = Φ.toFun p := rfl

lemma isOpenMap : IsOpenMap Φ.toFun := Φ.toHomeomorph.isOpenMap

lemma surjective : Function.Surjective Φ.toFun := Φ.bijective.2

lemma image_compl (S : Set Plane) : Φ.toFun '' Sᶜ = (Φ.toFun '' S)ᶜ :=
  (Set.image_compl_eq Φ.bijective)

lemma toHomeomorph_symm_equivariant (y : Plane) (k : Fin 2 → ℤ) :
    Φ.toHomeomorph.symm (y + lattice k) = Φ.toHomeomorph.symm y + lattice k := by
  apply Φ.injective
  have h1 : Φ.toFun (Φ.toHomeomorph.symm (y + lattice k)) = y + lattice k :=
    Φ.toHomeomorph.apply_symm_apply _
  have h2 := Φ.equivariant (Φ.toHomeomorph.symm y) k
  have h3 : Φ.toFun (Φ.toHomeomorph.symm y) = y := Φ.toHomeomorph.apply_symm_apply _
  rw [h1, h2, h3]

end AreaMap

lemma noTranslates_ball (c : Plane) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    NoTranslates (Metric.ball c ρ) := by
  intro y hy k hk hyk
  have h1 := Metric.mem_ball.1 hy
  have h2 := Metric.mem_ball.1 hyk
  have : ‖lattice k‖ < 2 * ρ := by
    calc ‖lattice k‖ = dist (y + lattice k) y := by simp [dist_eq_norm]
      _ ≤ dist (y + lattice k) c + dist c y := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add h2 (by rwa [dist_comm])
      _ = 2 * ρ := by ring
  have := one_le_norm_lattice hk
  linarith

lemma noTranslates_unitCell : NoTranslates unitCell := by
  intro y hy k hk hyk
  rw [← cellIndex_eq_zero_iff] at hy hyk
  rw [cellIndex_add, hy, zero_add] at hyk
  exact hk hyk

lemma lintegral_ball_le_cell {c : Plane} {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {F : Plane → ℝ≥0∞}
    (hF : ∀ p k, F (p + lattice k) = F p) :
    ∫⁻ y in Metric.ball c ρ, F y ≤ ∫⁻ y in unitCell, F y := by
  rw [lintegral_perSet_inter_cell Metric.isOpen_ball.measurableSet (noTranslates_ball c hρ) hF]
  exact lintegral_mono_set inter_subset_right

lemma AreaMap.noTranslates_image (Φ : AreaMap) {A : Set Plane} (hA : NoTranslates A) :
    NoTranslates (Φ.toFun '' A) := by
  rintro _ ⟨u, hu, rfl⟩ k hk ⟨u', hu', he⟩
  have he' : Φ.toFun u' = Φ.toFun (u + lattice k) := by rw [he, Φ.equivariant]
  exact hA u hu k hk (Φ.injective he' ▸ hu')

lemma AreaMap.perSet_image_unitCell (Φ : AreaMap) : perSet (Φ.toFun '' unitCell) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨v, rfl⟩ := Φ.surjective z
  rw [mem_perSet]
  refine ⟨-cellIndex v, v + lattice (-cellIndex v), ?_, ?_⟩
  · rw [← cellIndex_eq_zero_iff, cellIndex_add]; simp
  · exact Φ.equivariant v _

/-- Change of variables over the cell by an `AreaMap`, for a periodic integrand. -/
lemma AreaMap.lintegral_comp_unitCell (Φ : AreaMap) {H : Plane → ℝ≥0∞}
    (hH : ∀ p k, H (p + lattice k) = H p) :
    ∫⁻ u in unitCell, H (Φ.toFun u) = ∫⁻ z in unitCell, H z := by
  have hcell : MeasurableSet unitCell := TorusArea.unitCell_measurable
  rw [Φ.preserving.setLIntegral_comp_emb Φ.measurableEmbedding,
    lintegral_perSet_inter_cell (Φ.measurableSet_image hcell)
      (Φ.noTranslates_image noTranslates_unitCell) hH, Φ.perSet_image_unitCell, univ_inter]

/-! ## The area of the set of centers `c` whose moving disk contains `z` -/

lemma volume_periodicBall_inter_cell (y : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    volume (periodicBall y ρ ∩ unitCell) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [periodicBall_eq_perSet,
    volume_perSet_inter_cell_eq Metric.isOpen_ball.measurableSet (noTranslates_ball y hρ),
    volume_ball_plane y hρ0]

lemma mem_periodicBall_iff (y c : Plane) (ρ : ℝ) :
    y ∈ periodicBall c ρ ↔ c ∈ periodicBall y ρ := by
  simp only [periodicBall, mem_iUnion, Metric.mem_ball]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [lattice_neg, dist_eq_norm] at *
    calc ‖c - (y + -lattice k)‖ = ‖y - (c + lattice k)‖ := by
          rw [← norm_neg]; congr 1; abel
      _ < ρ := hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [lattice_neg, dist_eq_norm] at *
    calc ‖y - (c + -lattice k)‖ = ‖c - (y + lattice k)‖ := by
          rw [← norm_neg]; congr 1; abel
      _ < ρ := hk

/-- For each `z`, the set of centers `c` in the cell with `z ∈ Φ(B_ρ(c))` has area `πρ²`. -/
lemma AreaMap.volume_centers (Φ : AreaMap) (z : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    volume {c ∈ unitCell | z ∈ Φ.toFun '' periodicBall c ρ} = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  have : {c ∈ unitCell | z ∈ Φ.toFun '' periodicBall c ρ} =
      periodicBall (Φ.toHomeomorph.symm z) ρ ∩ unitCell := by
    ext c
    simp only [mem_setOf_eq, mem_inter_iff]
    refine and_comm.trans (and_congr_left fun _ => ?_)
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← mem_periodicBall_iff]
      have : Φ.toHomeomorph.symm (Φ.toFun y) = y := Φ.toHomeomorph.symm_apply_apply y
      rwa [this]
    · intro h
      refine ⟨Φ.toHomeomorph.symm z, ?_, ?_⟩
      · rwa [mem_periodicBall_iff]
      · exact Φ.toHomeomorph.apply_symm_apply z
  rw [this, volume_periodicBall_inter_cell _ hρ0 hρ]

/-! ## The moving disk `Φ(B_ρ(c))` -/

lemma isOpen_periodicBall (c : Plane) (ρ : ℝ) : IsOpen (periodicBall c ρ) :=
  isOpen_iUnion fun _ => Metric.isOpen_ball

lemma AreaMap.image_perSet (Φ : AreaMap) (A : Set Plane) :
    Φ.toFun '' perSet A = perSet (Φ.toFun '' A) := by
  ext y
  rw [mem_perSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_perSet.1 hx
    exact ⟨k, x + lattice k, hk, Φ.equivariant x k⟩
  · rintro ⟨k, a, ha, hay⟩
    refine ⟨a - lattice k, mem_perSet.2 ⟨k, by simpa using ha⟩, ?_⟩
    have := Φ.equivariant (a - lattice k) k
    rw [sub_add_cancel, hay] at this
    exact (add_right_cancel this).symm

lemma AreaMap.isOpen_image_periodicBall (Φ : AreaMap) (c : Plane) (ρ : ℝ) :
    IsOpen (Φ.toFun '' periodicBall c ρ) :=
  Φ.isOpenMap _ (isOpen_periodicBall c ρ)

lemma AreaMap.volume_image_periodicBall_inter_cell (Φ : AreaMap) (c : Plane) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    volume (Φ.toFun '' periodicBall c ρ ∩ unitCell) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [periodicBall_eq_perSet, Φ.image_perSet,
    volume_perSet_inter_cell_eq (Φ.measurableSet_image Metric.isOpen_ball.measurableSet)
      (Φ.noTranslates_image (noTranslates_ball c hρ)),
    Φ.volume_image, volume_ball_plane c hρ0]

/-- The inradius bound: a disk inside `Φ(B_ρ(c))` has radius at most `ρ`. -/
lemma AreaMap.le_of_ball_subset (Φ : AreaMap) {c z : Plane} {ρ s : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1 / 2) (h : Metric.ball z s ⊆ Φ.toFun '' periodicBall c ρ) : s ≤ ρ := by
  by_contra hlt
  push Not at hlt
  set r := min s (1 / 2) with hr
  have hρr : ρ < r := lt_min hlt hρ
  have hr0 : 0 ≤ r := hρ0.trans hρr.le
  have hΩper : IsPer (Φ.toFun '' periodicBall c ρ) := Φ.isPer_image (isPer_periodicBall c ρ)
  have hsub : Metric.ball z r ⊆ Φ.toFun '' periodicBall c ρ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans h
  have h1 : volume (Metric.ball z r) ≤ volume (Φ.toFun '' periodicBall c ρ ∩ unitCell) := by
    rw [← volume_perSet_inter_cell_eq Metric.isOpen_ball.measurableSet
      (noTranslates_ball z (min_le_right _ _))]
    exact measure_mono (inter_subset_inter_left _ (perSet_subset hΩper hsub))
  rw [volume_ball_plane z hr0, Φ.volume_image_periodicBall_inter_cell c hρ0 hρ.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hpi := Real.pi_pos
  nlinarith [mul_pos hpi (show 0 < r ^ 2 - ρ ^ 2 by nlinarith)]

lemma ball_infDist_subset {Ω : Set Plane} (z : Plane) : Metric.ball z (Metric.infDist z Ωᶜ) ⊆ Ω := by
  intro q hq
  by_contra hqΩ
  have := Metric.infDist_le_dist_of_mem (x := z) (show q ∈ Ωᶜ from hqΩ)
  rw [Metric.mem_ball, dist_comm] at hq
  linarith

/-- The gap is at most `ρ`. -/
lemma AreaMap.infDist_compl_le (Φ : AreaMap) (c z : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) :
    Metric.infDist z (Φ.toFun '' periodicBall c ρ)ᶜ ≤ ρ :=
  Φ.le_of_ball_subset hρ0 hρ (ball_infDist_subset z)

lemma AreaMap.compl_image_nonempty (Φ : AreaMap) (c : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1 / 2) : (Φ.toFun '' periodicBall c ρ)ᶜ.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
  have : Metric.ball (0 : Plane) 1 ⊆ Φ.toFun '' periodicBall c ρ := by rw [hne]; exact subset_univ _
  have := Φ.le_of_ball_subset hρ0 hρ this
  linarith

/-- A closest point to `z` outside the moving disk. -/
lemma AreaMap.exists_closest (Φ : AreaMap) (c z : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) :
    ∃ p ∈ (Φ.toFun '' periodicBall c ρ)ᶜ,
      Metric.infDist z (Φ.toFun '' periodicBall c ρ)ᶜ = dist z p :=
  ((Φ.isOpen_image_periodicBall c ρ).isClosed_compl).exists_infDist_eq_dist
    (Φ.compl_image_nonempty c hρ0 hρ) z

/-! ## Regularity in time -/

lemma exists_lattice_shift_mem_closedBall (p : Plane) :
    ∃ k : Fin 2 → ℤ, p + lattice k ∈ Metric.closedBall (0 : Plane) 2 := by
  let k : Fin 2 → ℤ := fun i => -⌊p i⌋
  have hk : ∀ i, (p + lattice k) i = Int.fract (p i) := fun i => by
    simp [k, lattice, ← Int.self_sub_floor, sub_eq_add_neg]
  refine ⟨k, ?_⟩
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

/-- A jointly continuous function of `(t, p)`, periodic in `p`, is bounded for `t` in a compact
interval. -/
lemma exists_bound_periodic_uncurry {G : ℝ → Plane → Plane} (hG : Continuous (Function.uncurry G))
    (hper : ∀ t p k, G t (p + lattice k) = G t p) (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ p, ‖G t p‖ ≤ B := by
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : Plane) 2) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht p => ?_⟩
  obtain ⟨k, hk⟩ := exists_lattice_shift_mem_closedBall p
  have := hB (t, p + lattice k) ⟨ht, hk⟩
  simp only [Function.uncurry_apply_pair, hper] at this
  exact this.trans (le_max_left _ _)

lemma lipschitzOnWith_Icc_of_hasDerivAt {f f' : ℝ → Plane} {a b : ℝ} {K : ℝ≥0}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ K) : LipschitzOnWith K f (Icc a b) := by
  rcases lt_or_ge a b with hab | hab
  · have h1 : LipschitzOnWith K f (Ioo a b) :=
      (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => by exact_mod_cast hb t ht)
    have := h1.closure (by rwa [closure_Ioo hab.ne])
    rwa [closure_Ioo hab.ne] at this
  · intro x hx y hy
    have hxy : x = y := le_antisymm (hx.2.trans (hab.trans hy.1)) (hy.2.trans (hab.trans hx.1))
    subst hxy
    simp

lemma dist_le_of_hasDerivAt {f f' : ℝ → Plane} {a b : ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ W) {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) :
    dist (f s) (f s') ≤ W * |s - s'| := by
  have := (lipschitzOnWith_Icc_of_hasDerivAt (K := ⟨W, hW⟩) hc hd hb).dist_le_mul s hs s' hs'
  rw [Real.dist_eq] at this
  exact this

lemma abs_log_sub_log_le {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have key : ∀ x y : ℝ, δ ≤ x → δ ≤ y → y ≤ x → Real.log x - Real.log y ≤ (x - y) / δ := by
    intro x y hx hy hyx
    have hy0 : 0 < y := hδ.trans_le hy
    have hx0 : 0 < x := hδ.trans_le hx
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / y by positivity)
    rw [Real.log_div hx0.ne' hy0.ne'] at h1
    calc Real.log x - Real.log y ≤ x / y - 1 := h1
      _ = (x - y) / y := by field_simp
      _ ≤ (x - y) / δ := div_le_div_of_nonneg_left (by linarith) hδ hy
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hδ.trans_le hy) h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm x y]
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hδ.trans_le hx) h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key y x hy hx h

/-! ## The distance to the complement of the moving disk, as a function of time -/

/-- `r_s` of the paper along a curve `Z` of particles: the distance from `Z s` to the complement of
`Ψ s (B_ρ(c))`. -/
def gapT (Z : ℝ → Plane) (Ψ : ℝ → AreaMap) (ρ : ℝ) (c : Plane) (s : ℝ) : ℝ :=
  Metric.infDist (Z s) ((Ψ s).toFun '' periodicBall c ρ)ᶜ

/-- `φ(s) = log (ρ / max δ r_s)`. -/
def phiT (Z : ℝ → Plane) (Ψ : ℝ → AreaMap) (ρ δ : ℝ) (c : Plane) (s : ℝ) : ℝ :=
  Real.log (ρ / max δ (gapT Z Ψ ρ c s))

lemma gapT_le_add {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ : ℝ} {c : Plane} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1 / 2) {s s' B W : ℝ} (hZ : dist (Z s) (Z s') ≤ B * |s - s'|)
    (hΨ : ∀ y, dist ((Ψ s).toFun y) ((Ψ s').toFun y) ≤ W * |s - s'|) :
    gapT Z Ψ ρ c s ≤ gapT Z Ψ ρ c s' + (B + W) * |s - s'| := by
  have hne := (Ψ s').compl_image_nonempty c hρ0 hρ
  have : gapT Z Ψ ρ c s - (B + W) * |s - s'| ≤ gapT Z Ψ ρ c s' := by
    unfold gapT
    rw [Metric.le_infDist hne]
    intro q hq
    rw [← (Ψ s').image_compl] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    have hq' : (Ψ s).toFun y ∈ ((Ψ s).toFun '' periodicBall c ρ)ᶜ := by
      rw [← (Ψ s).image_compl]; exact ⟨y, hy, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := Z s) hq'
    have h2 := dist_triangle (Z s) (Z s') ((Ψ s).toFun y)
    have h3 := dist_triangle (Z s) ((Ψ s').toFun y) ((Ψ s).toFun y)
    have h4 := hΨ y
    have h5 := dist_triangle (Z s) (Z s') ((Ψ s').toFun y)
    rw [dist_comm ((Ψ s').toFun y) ((Ψ s).toFun y)] at h3 
    have h6 := dist_triangle ((Ψ s').toFun y) ((Ψ s).toFun y) (Z s)
    nlinarith [dist_comm ((Ψ s).toFun y) ((Ψ s').toFun y), dist_comm (Z s) ((Ψ s').toFun y),
      dist_comm (Z s) ((Ψ s).toFun y), dist_comm ((Ψ s').toFun y) (Z s')]
  linarith

lemma gapT_nonneg (Z : ℝ → Plane) (Ψ : ℝ → AreaMap) (ρ : ℝ) (c : Plane) (s : ℝ) :
    0 ≤ gapT Z Ψ ρ c s := Metric.infDist_nonneg

lemma abs_phiT_sub_le {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ δ : ℝ} {c : Plane} (hρ : 0 < ρ)
    (hδ : 0 < δ) {s s' : ℝ} {K : ℝ}
    (h1 : gapT Z Ψ ρ c s ≤ gapT Z Ψ ρ c s' + K * |s - s'|)
    (h2 : gapT Z Ψ ρ c s' ≤ gapT Z Ψ ρ c s + K * |s - s'|) :
    |phiT Z Ψ ρ δ c s - phiT Z Ψ ρ δ c s'| ≤ K * |s - s'| / δ := by
  unfold phiT
  have hm : ∀ a, 0 < max δ a := fun a => lt_max_of_lt_left hδ
  rw [Real.log_div hρ.ne' (hm _).ne', Real.log_div hρ.ne' (hm _).ne']
  have : |Real.log (max δ (gapT Z Ψ ρ c s)) - Real.log (max δ (gapT Z Ψ ρ c s'))| ≤
      |max δ (gapT Z Ψ ρ c s) - max δ (gapT Z Ψ ρ c s')| / δ :=
    abs_log_sub_log_le hδ (le_max_left _ _) (le_max_left _ _)
  have h3 : |max δ (gapT Z Ψ ρ c s) - max δ (gapT Z Ψ ρ c s')| ≤ K * |s - s'| := by
    rw [abs_le]
    constructor
    · have : max δ (gapT Z Ψ ρ c s') ≤ max δ (gapT Z Ψ ρ c s) + K * |s - s'| := by
        refine max_le ?_ ?_
        · have : 0 ≤ K * |s - s'| := by
            have := gapT_nonneg Z Ψ ρ c s
            have := gapT_nonneg Z Ψ ρ c s'
            linarith
          linarith [le_max_left δ (gapT Z Ψ ρ c s)]
        · linarith [le_max_right δ (gapT Z Ψ ρ c s)]
      linarith
    · have : max δ (gapT Z Ψ ρ c s) ≤ max δ (gapT Z Ψ ρ c s') + K * |s - s'| := by
        refine max_le ?_ ?_
        · have : 0 ≤ K * |s - s'| := by
            have := gapT_nonneg Z Ψ ρ c s
            have := gapT_nonneg Z Ψ ρ c s'
            linarith
          linarith [le_max_left δ (gapT Z Ψ ρ c s')]
        · linarith [le_max_right δ (gapT Z Ψ ρ c s')]
      linarith
  have h4 : |Real.log ρ - Real.log (max δ (gapT Z Ψ ρ c s)) -
      (Real.log ρ - Real.log (max δ (gapT Z Ψ ρ c s')))| =
      |Real.log (max δ (gapT Z Ψ ρ c s)) - Real.log (max δ (gapT Z Ψ ρ c s'))| := by
    rw [← abs_neg]; congr 1; ring
  rw [h4]
  exact this.trans (div_le_div_of_nonneg_right h3 hδ.le)

/-! ## The derivative bound (19) -/

/-- Case `r > δ` of (19): the derivative of `φ` at a time `t` where the gap exceeds `δ`. -/
lemma phiT_deriv_eq {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ δ : ℝ} {c : Plane}
    (hρ0 : 0 < ρ) (hδ : 0 < δ) {w : Plane → Plane} {t : ℝ} {bv : Plane}
    (hZ : HasDerivAt Z bv t)
    (hΨ : ∀ y, HasDerivAt (fun s => (Ψ s).toFun y) (w ((Ψ t).toFun y)) t)
    {φ' : ℝ} (hφ : HasDerivAt (phiT Z Ψ ρ δ c) φ' t)
    (hr : δ < gapT Z Ψ ρ c t) {p : Plane} (hp : p ∉ (Ψ t).toFun '' periodicBall c ρ)
    (hpz : gapT Z Ψ ρ c t = dist (Z t) p) :
    φ' = inner ℝ (p - Z t) (bv - w p) / dist (Z t) p ^ 2 := by
  set y₁ := (Ψ t).toHomeomorph.symm p with hy₁
  have hy₁p : (Ψ t).toFun y₁ = p := (Ψ t).toHomeomorph.apply_symm_apply p
  have hy₁P : y₁ ∉ periodicBall c ρ := fun h => hp ⟨y₁, h, hy₁p⟩
  have hnot : ∀ s, (Ψ s).toFun y₁ ∈ ((Ψ s).toFun '' periodicBall c ρ)ᶜ := fun s => by
    rw [← (Ψ s).image_compl]; exact ⟨y₁, hy₁P, rfl⟩
  have hle : ∀ s, gapT Z Ψ ρ c s ≤ ‖Z s - (Ψ s).toFun y₁‖ := fun s => by
    have := Metric.infDist_le_dist_of_mem (x := Z s) (hnot s)
    rwa [dist_eq_norm] at this
  set v : ℝ → Plane := fun s => Z s - (Ψ s).toFun y₁ with hv
  have hvd : HasDerivAt v (bv - w p) t := by
    have := hZ.sub (hΨ y₁)
    rwa [hy₁p] at this
  have hvt : ‖v t‖ = gapT Z Ψ ρ c t := by
    rw [hpz, dist_eq_norm]; simp only [hv, hy₁p]
  have hvt0 : 0 < ‖v t‖ := by rw [hvt]; linarith
  have hnorm : ContinuousAt (fun s => ‖v s‖) t := hvd.continuousAt.norm
  have hev : ∀ᶠ s in 𝓝 t, δ < ‖v s‖ :=
    hnorm.eventually (lt_mem_nhds (show δ < ‖v t‖ by rw [hvt]; exact hr))
  -- the comparison function
  set ψ : ℝ → ℝ := fun s => Real.log ρ - (1 / 2) * Real.log (‖v s‖ ^ 2) with hψ
  have hψd : HasDerivAt ψ (-((1 / 2) * ((2 * inner ℝ (v t) (bv - w p)) / ‖v t‖ ^ 2))) t := by
    have h1 := (hvd.norm_sq).log (pow_ne_zero 2 hvt0.ne')
    exact ((h1.const_mul (1 / 2)).const_sub (Real.log ρ))
  have hmin : IsLocalMin (fun s => phiT Z Ψ ρ δ c s - ψ s) t := by
    filter_upwards [hev] with s hs
    have hvs : 0 < ‖v s‖ := hδ.trans hs
    have hr0 : 0 < max δ (gapT Z Ψ ρ c s) := lt_max_of_lt_left hδ
    have hmax : max δ (gapT Z Ψ ρ c s) ≤ ‖v s‖ := max_le hs.le (hle s)
    have hlog : Real.log (‖v s‖ ^ 2) = 2 * Real.log ‖v s‖ := by
      rw [Real.log_pow]; norm_num
    have h1 : Real.log (ρ / ‖v s‖) ≤ Real.log (ρ / max δ (gapT Z Ψ ρ c s)) :=
      Real.log_le_log (div_pos hρ0 hvs) (div_le_div_of_nonneg_left hρ0.le hr0 hmax)
    rw [Real.log_div hρ0.ne' hvs.ne'] at h1
    have h0 : phiT Z Ψ ρ δ c t - ψ t = 0 := by
      have hlog' : Real.log (‖v t‖ ^ 2) = 2 * Real.log ‖v t‖ := by
        rw [Real.log_pow]; norm_num
      show Real.log (ρ / max δ (gapT Z Ψ ρ c t)) - (Real.log ρ - 1 / 2 * Real.log (‖v t‖ ^ 2)) = 0
      rw [max_eq_right hr.le, ← hvt, Real.log_div hρ0.ne' hvt0.ne', hlog']; ring
    show phiT Z Ψ ρ δ c t - ψ t ≤ phiT Z Ψ ρ δ c s - ψ s
    rw [h0]
    show 0 ≤ Real.log (ρ / max δ (gapT Z Ψ ρ c s)) - (Real.log ρ - 1 / 2 * Real.log (‖v s‖ ^ 2))
    rw [hlog]
    linarith
  have heq := hmin.hasDerivAt_eq_zero (hφ.sub hψd)
  have hvt' : v t = Z t - p := by simp only [hv, hy₁p]
  have hn : ‖v t‖ = dist (Z t) p := hvt.trans hpz
  rw [hn, hvt'] at heq
  have hin : inner ℝ (Z t - p) (bv - w p) = -inner ℝ (p - Z t) (bv - w p) := by
    rw [← inner_neg_left]; congr 1; abel
  rw [hin] at heq
  have hd0 : dist (Z t) p ≠ 0 := by rw [← hn]; exact hvt0.ne'
  field_simp at heq
  field_simp
  linarith

/-- Equation (19) of the paper, in the form used here: at a time `t` where `φ` is differentiable,
`φ'(t) ≤ 1_{Ω_t(c)}(z) ((1/δ)|b − w z| + S)`. -/
lemma ofReal_phiT_deriv_le {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ δ : ℝ} {c : Plane}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (hδ : 0 < δ) {w : Plane → Plane} {t : ℝ} {bv : Plane}
    (hZ : HasDerivAt Z bv t)
    (hΨ : ∀ y, HasDerivAt (fun s => (Ψ s).toFun y) (w ((Ψ t).toFun y)) t)
    {φ' : ℝ} (hφ : HasDerivAt (phiT Z Ψ ρ δ c) φ' t)
    (hcont : ContinuousAt (gapT Z Ψ ρ c) t) {Sv : ℝ≥0∞}
    (hS : ∀ p, p ∉ (Ψ t).toFun '' periodicBall c ρ → δ < dist (Z t) p → dist (Z t) p ≤ ρ →
      dist (Z t) p = Metric.infDist (Z t) ((Ψ t).toFun '' periodicBall c ρ)ᶜ →
      ENNReal.ofReal (inner ℝ (p - Z t) (w (Z t) - w p) / dist (Z t) p ^ 2) ≤ Sv) :
    ENNReal.ofReal φ' ≤ ((Ψ t).toFun '' periodicBall c ρ).indicator
      (fun z => ENNReal.ofReal (‖bv - w z‖ / δ) + Sv) (Z t) := by
  rcases lt_trichotomy (gapT Z Ψ ρ c t) δ with hlt | heq | hgt
  · have h0 : φ' = 0 := by
      have hev : ∀ᶠ s in 𝓝 t, gapT Z Ψ ρ c s < δ := hcont.eventually (gt_mem_nhds hlt)
      have : HasDerivAt (phiT Z Ψ ρ δ c) 0 t := by
        refine (hasDerivAt_const t (Real.log (ρ / δ))).congr_of_eventuallyEq ?_
        filter_upwards [hev] with s hs
        simp only [phiT, max_eq_left hs.le]
      exact hφ.unique this
    simp [h0]
  · have h0 : φ' = 0 := by
      have hmax : IsLocalMax (phiT Z Ψ ρ δ c) t := by
        refine Filter.Eventually.of_forall fun s => ?_
        have h1 : max δ (gapT Z Ψ ρ c t) = δ := by rw [heq]; simp
        have h2 : δ ≤ max δ (gapT Z Ψ ρ c s) := le_max_left _ _
        simp only [phiT, h1]
        exact Real.log_le_log (div_pos hρ0 (lt_max_of_lt_left hδ))
          (div_le_div_of_nonneg_left hρ0.le hδ h2)
      exact hmax.hasDerivAt_eq_zero hφ
    simp [h0]
  · set Ω := (Ψ t).toFun '' periodicBall c ρ with hΩ
    have hz : Z t ∈ Ω := by
      by_contra hzΩ
      have := Metric.infDist_zero_of_mem (show Z t ∈ Ωᶜ from hzΩ)
      have h2 : gapT Z Ψ ρ c t = 0 := this
      linarith
    rw [Set.indicator_of_mem hz]
    obtain ⟨p, hp, hpz⟩ := (Ψ t).exists_closest c (Z t) hρ0.le hρ
    have hpz' : gapT Z Ψ ρ c t = dist (Z t) p := hpz
    have hφ' := phiT_deriv_eq hρ0 hδ hZ hΨ hφ hgt hp hpz'
    have hr : δ < dist (Z t) p := hpz' ▸ hgt
    have hrρ : dist (Z t) p ≤ ρ := by
      rw [← hpz']; exact (Ψ t).infDist_compl_le c (Z t) hρ0.le hρ
    have hdp : 0 < dist (Z t) p := hδ.trans hr
    have hS' := hS p hp hr hrρ hpz.symm
    have hsplit : bv - w p = (bv - w (Z t)) + (w (Z t) - w p) := by abel
    have hle : φ' ≤ ‖bv - w (Z t)‖ / δ +
        inner ℝ (p - Z t) (w (Z t) - w p) / dist (Z t) p ^ 2 := by
      rw [hφ', hsplit, inner_add_right, add_div]
      refine add_le_add ?_ le_rfl
      have hnp : ‖p - Z t‖ = dist (Z t) p := by rw [dist_comm, dist_eq_norm]
      calc inner ℝ (p - Z t) (bv - w (Z t)) / dist (Z t) p ^ 2
          ≤ ‖p - Z t‖ * ‖bv - w (Z t)‖ / dist (Z t) p ^ 2 := by
            gcongr; exact real_inner_le_norm _ _
        _ = ‖bv - w (Z t)‖ / dist (Z t) p := by rw [hnp]; field_simp
        _ ≤ ‖bv - w (Z t)‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ hr.le
    calc ENNReal.ofReal φ' ≤ ENNReal.ofReal (‖bv - w (Z t)‖ / δ +
          inner ℝ (p - Z t) (w (Z t) - w p) / dist (Z t) p ^ 2) := ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (‖bv - w (Z t)‖ / δ) +
          ENNReal.ofReal (inner ℝ (p - Z t) (w (Z t) - w p) / dist (Z t) p ^ 2) :=
        ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr

/-! ## The fundamental theorem of calculus for a Lipschitz function -/

lemma ofReal_integral_le_lintegral_ofReal {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  have h2 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ :=
    integral_mono hf h1 (fun x => le_max_left _ _)
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun x => le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        refine lintegral_congr fun x => ?_
        rcases le_total (f x) 0 with h | h
        · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

/-- If `f` is Lipschitz on `[a, b]` and its derivative is almost everywhere at most `g`, then
`f b - f a` is at most `∫ g`. -/
lemma ofReal_sub_le_lintegral {f : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ t, t ∈ Ioo a b → ∀ d, HasDerivAt f d t → ENNReal.ofReal d ≤ g t) :
    ENNReal.ofReal (f b - f a) ≤ ∫⁻ t in Ioo a b, g t := by
  have hf' : LipschitzOnWith K f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hac := hf'.absolutelyContinuousOnInterval
  have hFTC := hac.integral_deriv_eq_sub
  have hint := hac.intervalIntegrable_deriv
  rw [← hFTC, intervalIntegral.integral_of_le hab]
  have hint' : Integrable (deriv f) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint
  refine (ofReal_integral_le_lintegral_ofReal hint').trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine lintegral_mono_ae ?_
  have hdiff := hf.ae_differentiableWithinAt_of_mem_real
  have : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Ioo a b ∧ DifferentiableAt ℝ f t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdiff] with t ht htI
    exact ⟨htI, (ht ⟨htI.1.le, htI.2.le⟩).differentiableAt (Icc_mem_nhds htI.1 htI.2)⟩
  have hg' : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Ioo a b → ∀ d, HasDerivAt f d t →
      ENNReal.ofReal d ≤ g t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg] with t ht htI _ using ht htI
  filter_upwards [this, hg'] with t ht ht'
  exact ht' ht.1 _ ht.2.hasDerivAt

/-! ## Lipschitz bounds in time -/

lemma exists_lipschitz_flow (X : IncompressibleFlow) {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (h1 : t₁ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, ∀ u,
      dist (X.trajectory s u) (X.trajectory s' u) ≤ B * |s - s'| := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_periodic_uncurry X.smoothVelocity.continuous X.periodic 0 1
  refine ⟨B, hB0, fun s hs s' hs' u => ?_⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hs.1, hs.2.trans h1⟩
  have hs1' : s' ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hs'.1, hs'.2.trans h1⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => X.trajectory s u) (f' := fun t => X.velocity t (X.trajectory t u)) (C := B)
    (s := Icc (0 : ℝ) 1)
    (fun t ht => (X.solves t ht u).hasDerivWithinAt) (fun t ht => hB t ht _) (convex_Icc 0 1)
    hs1' hs1
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using this

lemma exists_lipschitz_frozen {w : Plane → Plane} (hw : Continuous w)
    (hper : ∀ p k, w (p + lattice k) = w p) {Ψ : ℝ → AreaMap} {t₀ t₁ : ℝ}
    (hc : ∀ y, ContinuousOn (fun s => (Ψ s).toFun y) (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => (Ψ s).toFun y) (w ((Ψ t).toFun y)) t) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, ∀ y,
      dist ((Ψ s).toFun y) ((Ψ s').toFun y) ≤ W * |s - s'| := by
  obtain ⟨W, hW⟩ := exists_bound_of_periodic hw hper
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  exact ⟨W, hW0, fun s hs s' hs' y =>
    dist_le_of_hasDerivAt hW0 (hc y) (fun t ht => hd t ht y) (fun t ht => hW _) hs hs'⟩

lemma gapT_lipschitzOn {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ : ℝ} {c : Plane} {t₀ t₁ B W : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2)
    (hZ : ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, dist (Z s) (Z s') ≤ B * |s - s'|)
    (hΨ : ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, ∀ y,
      dist ((Ψ s).toFun y) ((Ψ s').toFun y) ≤ W * |s - s'|) :
    LipschitzOnWith ⟨B + W, add_nonneg hB hW⟩ (gapT Z Ψ ρ c) (Icc t₀ t₁) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  have h1 := gapT_le_add (c := c) hρ0 hρ (hZ s hs s' hs') (hΨ s hs s' hs')
  have h2 := gapT_le_add (c := c) hρ0 hρ (hZ s' hs' s hs) (hΨ s' hs' s hs)
  rw [abs_sub_comm s' s] at h2
  show dist (gapT Z Ψ ρ c s) (gapT Z Ψ ρ c s') ≤ (B + W) * dist s s'
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith

lemma phiT_lipschitzOn {Z : ℝ → Plane} {Ψ : ℝ → AreaMap} {ρ δ : ℝ} {c : Plane} {t₀ t₁ B W : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hρ0 : 0 < ρ) (hδ : 0 < δ) (hρ : ρ < 1 / 2)
    (hZ : ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, dist (Z s) (Z s') ≤ B * |s - s'|)
    (hΨ : ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, ∀ y,
      dist ((Ψ s).toFun y) ((Ψ s').toFun y) ≤ W * |s - s'|) :
    LipschitzOnWith ⟨(B + W) / δ, div_nonneg (add_nonneg hB hW) hδ.le⟩
      (phiT Z Ψ ρ δ c) (Icc t₀ t₁) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  have h1 := gapT_le_add (c := c) hρ0.le hρ (hZ s hs s' hs') (hΨ s hs s' hs')
  have h2 := gapT_le_add (c := c) hρ0.le hρ (hZ s' hs' s hs) (hΨ s' hs' s hs)
  rw [abs_sub_comm s' s] at h2
  have := abs_phiT_sub_le (δ := δ) hρ0 hδ h1 h2
  show dist (phiT Z Ψ ρ δ c s) (phiT Z Ψ ρ δ c s') ≤ (B + W) / δ * dist s s'
  rw [Real.dist_eq, Real.dist_eq]
  calc _ ≤ (B + W) * |s - s'| / δ := this
    _ = _ := by ring

/-! ## The growth of `φ` for fixed `(u, c)` -/

/-- The integrand of Step 3 of the paper: `1_{Ω_t(c)}(z) ((1/δ) |b(t,z) - w z| + S t z c)` at the
point `z = X_t u`. -/
def growthIntegrand (X : IncompressibleFlow) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (S : ℝ → Plane → Plane → ℝ≥0∞) (ρ δ : ℝ) (t : ℝ) (u c : Plane) : ℝ≥0∞ :=
  ((Ψ t).toFun '' periodicBall c ρ).indicator
    (fun z => ENNReal.ofReal (‖X.velocity t z - w z‖ / δ) + S t z c) (X.trajectory t u)

lemma ofReal_log_gap_le (X : IncompressibleFlow) {ρ δ t₀ t₁ : ℝ} (Ψ : ℝ → AreaMap)
    {w : Plane → Plane} {S : ℝ → Plane → Plane → ℝ≥0∞}
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ ≤ 1 / 8) (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ ≤ 1)
    (hw : Continuous w) (hper : ∀ p k, w (p + lattice k) = w p)
    (hc : ∀ y, ContinuousOn (fun s => (Ψ s).toFun y) (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => (Ψ s).toFun y) (w ((Ψ t).toFun y)) t)
    (hS : ∀ t ∈ Ioo t₀ t₁, ∀ c z p, p ∉ (Ψ t).toFun '' periodicBall c ρ → δ < dist z p →
      dist z p ≤ ρ → dist z p = Metric.infDist z ((Ψ t).toFun '' periodicBall c ρ)ᶜ →
        ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤ S t z c) (u c : Plane) :
    ENNReal.ofReal (Real.log (ρ / max δ (gap (X.trajectory t₁) (Ψ t₁).toFun ρ u c))) ≤
      ENNReal.ofReal (Real.log (ρ / max δ (gap (X.trajectory t₀) (Ψ t₀).toFun ρ u c))) +
        ∫⁻ t in Ioo t₀ t₁, growthIntegrand X Ψ w S ρ δ t u c := by
  have hρ0 : 0 < ρ := hδ.trans hδρ
  have hρ2 : ρ < 1 / 2 := by linarith
  obtain ⟨B, hB0, hB⟩ := exists_lipschitz_flow X h0 h1
  obtain ⟨W, hW0, hW⟩ := exists_lipschitz_frozen hw hper hc hd
  set Z : ℝ → Plane := fun s => X.trajectory s u with hZ
  have hφ := phiT_lipschitzOn (Z := Z) (Ψ := Ψ) (c := c) (δ := δ) hB0 hW0 hρ0 hδ hρ2
    (fun s hs s' hs' => hB s hs s' hs' u) hW
  have hg := gapT_lipschitzOn (Z := Z) (Ψ := Ψ) (c := c) hB0 hW0 hρ0.le hρ2
    (fun s hs s' hs' => hB s hs s' hs' u) hW
  have key := ofReal_sub_le_lintegral h01 hφ (g := fun t => growthIntegrand X Ψ w S ρ δ t u c) ?_
  · have hle : phiT Z Ψ ρ δ c t₁ ≤ phiT Z Ψ ρ δ c t₀ + (phiT Z Ψ ρ δ c t₁ - phiT Z Ψ ρ δ c t₀) := by
      linarith
    calc ENNReal.ofReal (phiT Z Ψ ρ δ c t₁)
        ≤ ENNReal.ofReal (phiT Z Ψ ρ δ c t₀ + (phiT Z Ψ ρ δ c t₁ - phiT Z Ψ ρ δ c t₀)) :=
          ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (phiT Z Ψ ρ δ c t₀) +
          ENNReal.ofReal (phiT Z Ψ ρ δ c t₁ - phiT Z Ψ ρ δ c t₀) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (phiT Z Ψ ρ δ c t₀) +
          ∫⁻ t in Ioo t₀ t₁, growthIntegrand X Ψ w S ρ δ t u c := add_le_add le_rfl key
  · refine Filter.Eventually.of_forall fun t ht d hdt => ?_
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩
    have hcont : ContinuousAt (gapT Z Ψ ρ c) t :=
      (hg.continuousOn).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact ofReal_phiT_deriv_le hρ0 hρ2 hδ (X.solves t ht1 u) (fun y => hd t ht y) hdt hcont
      (hS t ht c (X.trajectory t u))

/-! ## Measurability of the moving disks -/

/-- A family of maps, continuous in time for each point, is jointly measurable. -/
lemma measurable_uncurry_areaMap (Ψ : ℝ → AreaMap) (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y) :
    Measurable (fun q : ℝ × Plane => (Ψ q.1).toFun q.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t y => (Ψ t).toFun y) hcg
    (fun t => (Ψ t).continuous.measurable)

/-- The set `{(t, z, c) | z ∈ Ψ t (B_ρ(c))}` is measurable. -/
lemma measurableSet_moving (Ψ : ℝ → AreaMap) (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y)
    (ρ : ℝ) :
    MeasurableSet {q : ℝ × Plane × Plane | q.2.1 ∈ (Ψ q.1).toFun '' periodicBall q.2.2 ρ} := by
  have hF := measurable_uncurry_areaMap Ψ hcg
  set E : ℝ × Plane × Plane → ℝ × Plane × Plane :=
    fun q => (q.1, (Ψ q.1).toFun q.2.1, q.2.2) with hE
  have hEm : Measurable E := by
    refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
    exact hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hEi : Function.Injective E := by
    rintro ⟨t, y, c⟩ ⟨t', y', c'⟩ h
    simp only [hE, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, rfl⟩ := h
    rw [(Ψ t).injective h2]
  have hP : IsOpen {q : ℝ × Plane × Plane | q.2.1 ∈ periodicBall q.2.2 ρ} := by
    have : {q : ℝ × Plane × Plane | q.2.1 ∈ periodicBall q.2.2 ρ} =
        ⋃ k : Fin 2 → ℤ, {q | dist q.2.1 (q.2.2 + lattice k) < ρ} := by
      ext q; simp [periodicBall]
    rw [this]
    refine isOpen_iUnion fun k => isOpen_lt ?_ continuous_const
    fun_prop
  have : {q : ℝ × Plane × Plane | q.2.1 ∈ (Ψ q.1).toFun '' periodicBall q.2.2 ρ} =
      E '' {q : ℝ × Plane × Plane | q.2.1 ∈ periodicBall q.2.2 ρ} := by
    ext ⟨t, z, c⟩
    simp only [mem_setOf_eq, mem_image, hE, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨t, y, c, hy, rfl, rfl, rfl⟩
    · rintro ⟨t', y, c', hy, rfl, rfl, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [this]
  exact hP.measurableSet.image_of_measurable_injOn hEm hEi.injOn

/-! ## Measurability and periodicity of the integrand -/

/-- The time-`t` map of an `IncompressibleFlow` as an `AreaMap`, for `t ∈ [0, 1]`. -/
def trajectoryMap (X : IncompressibleFlow) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : AreaMap where
  toFun := X.trajectory t
  continuous := trajectory_continuous X t
  bijective := ⟨trajectory_injective X ht, trajectory_surjective X ht⟩
  equivariant := X.equivariant t
  preserving := X.preservesArea t ht

/-- The `z`-integrand `1_{Ω_t(c)}(z) ((1/δ)|b(t,z) - w z| + S t z c)`. -/
def stepIntegrand (X : IncompressibleFlow) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (S : ℝ → Plane → Plane → ℝ≥0∞) (ρ δ : ℝ) (t : ℝ) (z c : Plane) : ℝ≥0∞ :=
  ((Ψ t).toFun '' periodicBall c ρ).indicator
    (fun z => ENNReal.ofReal (‖X.velocity t z - w z‖ / δ) + S t z c) z

lemma growthIntegrand_eq (X : IncompressibleFlow) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (S : ℝ → Plane → Plane → ℝ≥0∞) (ρ δ t : ℝ) (u c : Plane) :
    growthIntegrand X Ψ w S ρ δ t u c = stepIntegrand X Ψ w S ρ δ t (X.trajectory t u) c := rfl

lemma measurable_stepIntegrand (X : IncompressibleFlow) {Ψ : ℝ → AreaMap}
    (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y) {w : Plane → Plane} (hw : Continuous w)
    {S : ℝ → Plane → Plane → ℝ≥0∞}
    (hS : Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2)) (ρ δ : ℝ) :
    Measurable (fun q : ℝ × Plane × Plane => stepIntegrand X Ψ w S ρ δ q.1 q.2.1 q.2.2) := by
  set 𝒪 := {q : ℝ × Plane × Plane | q.2.1 ∈ (Ψ q.1).toFun '' periodicBall q.2.2 ρ} with h𝒪
  set f : ℝ × Plane × Plane → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (‖X.velocity q.1 q.2.1 - w q.2.1‖ / δ) + S q.1 q.2.1 q.2.2 with hf
  have hfm : Measurable f := by
    refine Measurable.add ?_ hS
    refine ENNReal.measurable_ofReal.comp ?_
    have : Continuous fun q : ℝ × Plane × Plane => X.velocity q.1 q.2.1 := by
      have := X.smoothVelocity.continuous
      exact this.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    refine Measurable.div_const (Measurable.norm ?_) _
    exact (this.sub (hw.comp (continuous_fst.comp continuous_snd))).measurable
  have : (fun q : ℝ × Plane × Plane => stepIntegrand X Ψ w S ρ δ q.1 q.2.1 q.2.2) =
      𝒪.indicator f := by
    classical
    funext q
    simp only [stepIntegrand, Set.indicator]
    exact if_congr Iff.rfl rfl rfl
  rw [this]
  exact hfm.indicator (measurableSet_moving Ψ hcg ρ)

lemma measurable_growthIntegrand (X : IncompressibleFlow) {Ψ : ℝ → AreaMap}
    (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y) {w : Plane → Plane} (hw : Continuous w)
    {S : ℝ → Plane → Plane → ℝ≥0∞}
    (hS : Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2)) (ρ δ : ℝ) :
    Measurable (fun q : ℝ × Plane × Plane => growthIntegrand X Ψ w S ρ δ q.1 q.2.1 q.2.2) := by
  have hT : Continuous (fun q : ℝ × Plane × Plane => (q.1, X.trajectory q.1 q.2.1, q.2.2)) := by
    have h1 := X.smoothTrajectory.continuous
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
    exact h1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (measurable_stepIntegrand X hcg hw hS ρ δ).comp hT.measurable

lemma stepIntegrand_add_lattice (X : IncompressibleFlow) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (hper : ∀ p k, w (p + lattice k) = w p) (S : ℝ → Plane → Plane → ℝ≥0∞)
    (hSper : ∀ t z c k, S t (z + lattice k) c = S t z c) (ρ δ t : ℝ) (z c : Plane)
    (k : Fin 2 → ℤ) :
    stepIntegrand X Ψ w S ρ δ t (z + lattice k) c = stepIntegrand X Ψ w S ρ δ t z c := by
  have hΩ : IsPer ((Ψ t).toFun '' periodicBall c ρ) := (Ψ t).isPer_image (isPer_periodicBall c ρ)
  unfold stepIntegrand
  by_cases h : z ∈ (Ψ t).toFun '' periodicBall c ρ
  · have h' := (hΩ _ k).2 h
    simp [Set.indicator, h, h', X.periodic, hper, hSper]
  · have h' : z + lattice k ∉ (Ψ t).toFun '' periodicBall c ρ := fun hh => h ((hΩ _ k).1 hh)
    simp [Set.indicator, h, h']

lemma growthIntegrand_add_lattice (X : IncompressibleFlow) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (hper : ∀ p k, w (p + lattice k) = w p) (S : ℝ → Plane → Plane → ℝ≥0∞)
    (hSper : ∀ t z c k, S t (z + lattice k) c = S t z c) (ρ δ t : ℝ) (u c : Plane)
    (k : Fin 2 → ℤ) :
    growthIntegrand X Ψ w S ρ δ t (u + lattice k) c = growthIntegrand X Ψ w S ρ δ t u c := by
  rw [growthIntegrand_eq, growthIntegrand_eq, X.equivariant]
  exact stepIntegrand_add_lattice X Ψ w hper S hSper ρ δ t _ c k

/-! ## The integral over the cell at a fixed time -/

lemma lintegral_cell_swap_comp (Φ : AreaMap) {K : Plane → Plane → ℝ≥0∞}
    (hK : Measurable (fun q : Plane × Plane => K q.1 q.2))
    (hper : ∀ z c k, K (z + lattice k) c = K z c) :
    ∫⁻ c in unitCell, ∫⁻ u in unitCell, K (Φ.toFun u) c =
      ∫⁻ z in unitCell, ∫⁻ c in unitCell, K z c := by
  have hm : Measurable (fun p : Plane × Plane => K (Φ.toFun p.2) p.1) :=
    hK.comp ((Φ.continuous.measurable.comp measurable_snd).prodMk measurable_fst)
  have h1 : ∫⁻ c in unitCell, ∫⁻ u in unitCell, K (Φ.toFun u) c =
      ∫⁻ u in unitCell, ∫⁻ c in unitCell, K (Φ.toFun u) c :=
    lintegral_lintegral_swap (μ := volume.restrict unitCell) (ν := volume.restrict unitCell)
      (f := fun c u => K (Φ.toFun u) c) hm.aemeasurable
  have h2 := Φ.lintegral_comp_unitCell (H := fun z => ∫⁻ c in unitCell, K z c)
    (fun p k => by simp only [hper])
  exact h1.trans h2

lemma measurableSet_centers (Ψ : ℝ → AreaMap) (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y)
    (ρ t : ℝ) (z : Plane) :
    MeasurableSet {c : Plane | z ∈ (Ψ t).toFun '' periodicBall c ρ} :=
  by
  have hm : Measurable (fun c : Plane => ((t, z, c) : ℝ × Plane × Plane)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact hm (measurableSet_moving Ψ hcg ρ)

lemma lintegral_cell_stepIntegrand (X : IncompressibleFlow) {Ψ : ℝ → AreaMap}
    (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y) {w : Plane → Plane} (hw : Continuous w)
    (hper : ∀ p k, w (p + lattice k) = w p) {S : ℝ → Plane → Plane → ℝ≥0∞}
    (hS : Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2))
    (hSper : ∀ t z c k, S t (z + lattice k) c = S t z c) {ρ δ t : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫⁻ c in unitCell, ∫⁻ u in unitCell, growthIntegrand X Ψ w S ρ δ t u c =
      (ENNReal.ofReal (Real.pi * ρ ^ 2) *
        ∫⁻ z in unitCell, ENNReal.ofReal (‖X.velocity t z - w z‖ / δ)) +
      ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ ((Ψ t).toFun '' periodicBall c ρ), S t z c := by
  classical
  have hts : Measurable (fun q : Plane × Plane => ((t, q) : ℝ × Plane × Plane)) :=
    measurable_const.prodMk measurable_id
  have hm := measurable_stepIntegrand X hcg hw hS ρ δ
  have hKm : Measurable (fun q : Plane × Plane => stepIntegrand X Ψ w S ρ δ t q.1 q.2) :=
    (Measurable.comp (g := fun q : ℝ × Plane × Plane => stepIntegrand X Ψ w S ρ δ q.1 q.2.1 q.2.2)
      hm hts : _)
  have hKper : ∀ z c k, stepIntegrand X Ψ w S ρ δ t (z + lattice k) c =
      stepIntegrand X Ψ w S ρ δ t z c := fun z c k =>
    stepIntegrand_add_lattice X Ψ w hper S hSper ρ δ t z c k
  have h1 : ∫⁻ c in unitCell, ∫⁻ u in unitCell, growthIntegrand X Ψ w S ρ δ t u c =
      ∫⁻ z in unitCell, ∫⁻ c in unitCell, stepIntegrand X Ψ w S ρ δ t z c :=
    lintegral_cell_swap_comp (trajectoryMap X ht) (K := stepIntegrand X Ψ w S ρ δ t) hKm hKper
  rw [h1]
  set a : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (‖X.velocity t z - w z‖ / δ) with ha
  have hvel : Continuous fun z => X.velocity t z :=
    X.smoothVelocity.continuous.comp (continuous_const.prodMk continuous_id)
  have ham : Measurable a := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.div_const (Measurable.norm (hvel.sub hw).measurable) _
  have hBm : ∀ z, MeasurableSet {c : Plane | z ∈ (Ψ t).toFun '' periodicBall c ρ} :=
    measurableSet_centers Ψ hcg ρ t
  have hK : ∀ z c, stepIntegrand X Ψ w S ρ δ t z c =
      {c | z ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator (fun _ => a z) c +
      {c | z ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator (fun c => S t z c) c := by
    intro z c
    by_cases h : z ∈ (Ψ t).toFun '' periodicBall c ρ
    · have h' : c ∈ {c | z ∈ (Ψ t).toFun '' periodicBall c ρ} := h
      rw [stepIntegrand, Set.indicator_of_mem h, Set.indicator_of_mem h', Set.indicator_of_mem h']
    · have h' : c ∉ {c | z ∈ (Ψ t).toFun '' periodicBall c ρ} := h
      rw [stepIntegrand, Set.indicator_of_notMem h, Set.indicator_of_notMem h',
        Set.indicator_of_notMem h', add_zero]
  have hcenters : ∀ z, volume ({c : Plane | z ∈ (Ψ t).toFun '' periodicBall c ρ} ∩ unitCell) =
      ENNReal.ofReal (Real.pi * ρ ^ 2) := fun z => by
    rw [← (Ψ t).volume_centers z hρ0 hρ]
    congr 1
    ext c; simp [and_comm]
  have h2 : ∀ z, ∫⁻ c in unitCell, stepIntegrand X Ψ w S ρ δ t z c =
      a z * ENNReal.ofReal (Real.pi * ρ ^ 2) +
      ∫⁻ c in unitCell, {c | z ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator
        (fun c => S t z c) c := by
    intro z
    simp only [hK]
    rw [lintegral_add_left (measurable_const.indicator (hBm z)),
      lintegral_indicator_const (hBm z), Measure.restrict_apply (hBm z), hcenters z]
  simp only [h2]
  rw [lintegral_add_left (ham.mul_const _), lintegral_mul_const _ ham, mul_comm]
  congr 1
  have hmeas : Measurable (fun p : Plane × Plane =>
      {c : Plane | p.1 ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator (fun c => S t p.1 c) p.2) := by
    have h0 : Measurable ({q : ℝ × Plane × Plane |
        q.2.1 ∈ (Ψ q.1).toFun '' periodicBall q.2.2 ρ}.indicator
          (fun q => S q.1 q.2.1 q.2.2)) :=
      hS.indicator (measurableSet_moving Ψ hcg ρ)
    have h3 := Measurable.comp (g := {q : ℝ × Plane × Plane |
        q.2.1 ∈ (Ψ q.1).toFun '' periodicBall q.2.2 ρ}.indicator
          (fun q => S q.1 q.2.1 q.2.2)) h0 hts
    convert h3 using 1
    funext p
    exact if_congr Iff.rfl rfl rfl
  rw [lintegral_lintegral_swap (μ := volume.restrict unitCell) (ν := volume.restrict unitCell)
    (f := fun z c => {c : Plane | z ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator
      (fun c => S t z c) c) hmeas.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hΩm : MeasurableSet ((Ψ t).toFun '' periodicBall c ρ) :=
    ((Ψ t).isOpen_image_periodicBall c ρ).measurableSet
  have : (fun z : Plane => {c : Plane | z ∈ (Ψ t).toFun '' periodicBall c ρ}.indicator
      (fun c => S t z c) c) =
      ((Ψ t).toFun '' periodicBall c ρ).indicator (fun z => S t z c) := by
    funext z; exact if_congr Iff.rfl rfl rfl
  rw [this, lintegral_indicator hΩm, Measure.restrict_restrict hΩm, inter_comm]

/-! ## Exchanging the integrals in `t`, `u` and `c` -/

lemma lintegral_swap_three {G : ℝ → Plane → Plane → ℝ≥0∞}
    (hG : Measurable (fun q : ℝ × Plane × Plane => G q.1 q.2.1 q.2.2)) (I : Set ℝ) :
    ∫⁻ c in unitCell, ∫⁻ u in unitCell, ∫⁻ t in I, G t u c =
      ∫⁻ t in I, ∫⁻ c in unitCell, ∫⁻ u in unitCell, G t u c := by
  have h1 : ∀ c : Plane, ∫⁻ u in unitCell, ∫⁻ t in I, G t u c =
      ∫⁻ t in I, ∫⁻ u in unitCell, G t u c := fun c => by
    have hm : Measurable (fun p : Plane × ℝ => G p.2 p.1 c) :=
      Measurable.comp (g := fun q : ℝ × Plane × Plane => G q.1 q.2.1 q.2.2) hG
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    exact lintegral_lintegral_swap (μ := volume.restrict unitCell) (ν := volume.restrict I)
      (f := fun u t => G t u c) hm.aemeasurable
  simp only [h1]
  have hm : Measurable (fun p : Plane × ℝ => ∫⁻ u in unitCell, G p.2 u p.1) := by
    have hF : Measurable (fun p : (ℝ × Plane) × Plane => G p.1.1 p.2 p.1.2) :=
      Measurable.comp (g := fun q : ℝ × Plane × Plane => G q.1 q.2.1 q.2.2) hG
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have := hF.lintegral_prod_right' (ν := volume.restrict unitCell)
    exact this.comp (measurable_snd.prodMk measurable_fst)
  exact lintegral_lintegral_swap (μ := volume.restrict unitCell) (ν := volume.restrict I)
    (f := fun c t => ∫⁻ u in unitCell, G t u c) hm.aemeasurable

/-! ## The growth of the energy -/

/-- Integrating the pointwise bound over `u` and `c` and exchanging the integrals. -/
lemma energy_le_of_pointwise {ρ δ : ℝ} (hρ2 : ρ ≤ 1 / 2) (X₁ Φ₁ X₀ Φ₀ : Plane → Plane)
    {G : ℝ → Plane → Plane → ℝ≥0∞}
    (hG : Measurable (fun q : ℝ × Plane × Plane => G q.1 q.2.1 q.2.2))
    (hGper : ∀ t u c k, G t (u + lattice k) c = G t u c) (I : Set ℝ)
    (hbound : ∀ u c, ENNReal.ofReal (Real.log (ρ / max δ (gap X₁ Φ₁ ρ u c))) ≤
      ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c))) + ∫⁻ t in I, G t u c) :
    energy ρ δ X₁ Φ₁ ≤ energy ρ δ X₀ Φ₀ +
      ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
        ∫⁻ t in I, ∫⁻ c in unitCell, ∫⁻ u in unitCell, G t u c := by
  set B : Plane → Plane → ℝ≥0∞ := fun u c => ∫⁻ t in I, G t u c with hBdef
  have hBm : Measurable (fun p : Plane × Plane => B p.1 p.2) := by
    have hF : Measurable (fun p : (Plane × Plane) × ℝ => G p.2 p.1.1 p.1.2) :=
      Measurable.comp (g := fun q : ℝ × Plane × Plane => G q.1 q.2.1 q.2.2) hG
        (measurable_snd.prodMk (measurable_fst))
    exact hF.lintegral_prod_right' (ν := volume.restrict I)
  have hBper : ∀ u c k, B (u + lattice k) c = B u c := fun u c k => by
    simp only [hBdef, hGper]
  have hI' : Measurable (fun c : Plane => ∫⁻ u in unitCell, B u c) := by
    have := hBm.comp (measurable_snd.prodMk measurable_fst : Measurable
      fun p : Plane × Plane => (p.2, p.1))
    exact this.lintegral_prod_right' (ν := volume.restrict unitCell)
  have hpt : ∀ c, ∫⁻ u in Metric.ball c ρ,
      ENNReal.ofReal (Real.log (ρ / max δ (gap X₁ Φ₁ ρ u c))) ≤
      (∫⁻ u in Metric.ball c ρ, ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c)))) +
        ∫⁻ u in unitCell, B u c := fun c => by
    calc _ ≤ ∫⁻ u in Metric.ball c ρ,
          (ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c))) + B u c) :=
          lintegral_mono fun u => hbound u c
      _ = (∫⁻ u in Metric.ball c ρ, ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c)))) +
          ∫⁻ u in Metric.ball c ρ, B u c :=
          lintegral_add_right _ (hBm.comp (measurable_id.prodMk measurable_const))
      _ ≤ _ := by
          exact add_le_add le_rfl
            (lintegral_ball_le_cell (F := fun u => B u c) hρ2 (fun p k => hBper p c k))
  have hsw := lintegral_swap_three hG I
  unfold energy
  calc ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) * ∫⁻ c in unitCell, ∫⁻ u in Metric.ball c ρ,
        ENNReal.ofReal (Real.log (ρ / max δ (gap X₁ Φ₁ ρ u c)))
      ≤ ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) * ∫⁻ c in unitCell,
        ((∫⁻ u in Metric.ball c ρ, ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c)))) +
          ∫⁻ u in unitCell, B u c) := by
        gcongr with c
        exact hpt c
    _ = ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
          ((∫⁻ c in unitCell, ∫⁻ u in Metric.ball c ρ,
            ENNReal.ofReal (Real.log (ρ / max δ (gap X₀ Φ₀ ρ u c)))) +
          ∫⁻ c in unitCell, ∫⁻ u in unitCell, B u c) := by
        rw [lintegral_add_right _ hI']
    _ = _ := by
        rw [mul_add, hsw]

theorem energy_growth_aux (X : IncompressibleFlow) (ρ δ t₀ t₁ : ℝ) (Ψ : ℝ → AreaMap)
    (w : Plane → Plane) (S : ℝ → Plane → Plane → ℝ≥0∞)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ ≤ 1 / 8) (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ ≤ 1)
    (hw : Continuous w) (hper : ∀ p k, w (p + lattice k) = w p)
    (hcg : ∀ y, Continuous fun s => (Ψ s).toFun y)
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => (Ψ s).toFun y) (w ((Ψ t).toFun y)) t)
    (hS : Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2))
    (hSper : ∀ t z c k, S t (z + lattice k) c = S t z c)
    (hSb : ∀ t ∈ Ioo t₀ t₁, ∀ c z p, p ∉ (Ψ t).toFun '' periodicBall c ρ → δ < dist z p →
      dist z p ≤ ρ → dist z p = Metric.infDist z ((Ψ t).toFun '' periodicBall c ρ)ᶜ →
        ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤ S t z c) :
    energy ρ δ (X.trajectory t₁) (Ψ t₁).toFun ≤ energy ρ δ (X.trajectory t₀) (Ψ t₀).toFun +
      ∫⁻ t in Ioo t₀ t₁,
        ((ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ) +
          ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
            ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ ((Ψ t).toFun '' periodicBall c ρ), S t z c) := by
  have hρ0 : 0 < ρ := hδ.trans hδρ
  have hρ2 : ρ ≤ 1 / 2 := by linarith
  have hc : ∀ y, ContinuousOn (fun s => (Ψ s).toFun y) (Icc t₀ t₁) := fun y => (hcg y).continuousOn
  have key := energy_le_of_pointwise (δ := δ) hρ2 (X.trajectory t₁) (Ψ t₁).toFun
    (X.trajectory t₀) (Ψ t₀).toFun (G := growthIntegrand X Ψ w S ρ δ)
    (measurable_growthIntegrand X hcg hw hS ρ δ)
    (fun t u c k => growthIntegrand_add_lattice X Ψ w hper S hSper ρ δ t u c k) (Ioo t₀ t₁)
    (fun u c => ofReal_log_gap_le X Ψ hδ hδρ hρ h0 h01 h1 hw hper hc hd hSb u c)
  refine key.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩
  rw [lintegral_cell_stepIntegrand X hcg hw hper hS hSper hρ0.le hρ2 ht1, mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have h2 : 1 / (Real.pi * ρ ^ 2) * (Real.pi * ρ ^ 2) = 1 := by
    have := Real.pi_pos
    field_simp
  rw [h2, ENNReal.ofReal_one, one_mul]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Step 3 of Section 6 on one interval. -/
theorem energy_growth : EnergyGrowth := by
  intro X ρ δ t₀ t₁ Ψ w S hδ hδρ hρ h0 h01 h1 hw hper hc hd hS hSper hSb
  set cl : ℝ → ℝ := fun t => max t₀ (min t t₁) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ t, cl t ∈ Icc t₀ t₁ := fun t =>
    ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩
  have hcleq : ∀ t ∈ Icc t₀ t₁, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  set Ψ' : ℝ → AreaMap := fun t => Ψ (cl t) with hΨ'
  have hcg : ∀ y, Continuous fun s => (Ψ' s).toFun y := fun y =>
    (hc y).comp_continuous hclc hclm
  have hd' : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => (Ψ' s).toFun y) (w ((Ψ' t).toFun y)) t := by
    intro t ht y
    have hev : (fun s => (Ψ s).toFun y) =ᶠ[𝓝 t] fun s => (Ψ' s).toFun y := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [hΨ', hcleq s ⟨hs.1.le, hs.2.le⟩]
    have := (hd t ht y).congr_of_eventuallyEq hev.symm
    simpa only [hΨ', hcleq t ⟨ht.1.le, ht.2.le⟩] using this
  have hSb' : ∀ t ∈ Ioo t₀ t₁, ∀ c z p, p ∉ (Ψ' t).toFun '' periodicBall c ρ → δ < dist z p →
      dist z p ≤ ρ → dist z p = Metric.infDist z ((Ψ' t).toFun '' periodicBall c ρ)ᶜ →
        ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤ S t z c := by
    intro t ht
    simpa only [hΨ', hcleq t ⟨ht.1.le, ht.2.le⟩] using hSb t ht
  have key := energy_growth_aux X ρ δ t₀ t₁ Ψ' w S hδ hδρ hρ h0 h01 h1 hw hper hcg hd' hS hSper hSb'
  have e1 : Ψ' t₁ = Ψ t₁ := by simp only [hΨ', hcleq t₁ ⟨h01, le_rfl⟩]
  have e0 : Ψ' t₀ = Ψ t₀ := by simp only [hΨ', hcleq t₀ ⟨le_rfl, h01⟩]
  rw [e1, e0] at key
  refine key.trans (add_le_add le_rfl (le_of_eq ?_))
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  simp only [hΨ', hcleq t ⟨ht.1.le, ht.2.le⟩]

end Bressan.DoubleLog
