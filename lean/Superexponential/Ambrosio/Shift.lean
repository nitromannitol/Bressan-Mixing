import Superexponential.Ambrosio.Statements
import Superexponential.ChordCells

/-!
# Uniqueness and stability for the field of a shift

The field `u = shiftField α β s ∘ project` of a shift has first coordinate `0` and second
coordinate `s · 1[project p ∈ column α β]`, which depends only on `p 0`.  Hence every flow of `u`
(or of a mollification of `u`) keeps the first coordinate constant, so that the velocity along each
trajectory is constant, and the time-one map is the translation `x ↦ x + u x`.

* `shiftUniqueness` (Ambrosio's Theorem 6.4 for a shift),
* `shiftStability` (Ambrosio's Theorem 6.6 for a shift, under mollification).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff Classical

namespace Superexponential.Ambrosio

/-! ## The field of a shift -/

/-- The field of a shift lifted to the plane. -/
lemma shiftField_project_apply (α β s : ℝ) (p : Plane) :
    (shiftField α β s ∘ project) p =
      if project p ∈ column α β then (WithLp.toLp 2 ![0, s] : Plane) else 0 := by
  simp [shiftField]

lemma shiftField_apply_zero (α β s : ℝ) (p : Plane) : (shiftField α β s ∘ project) p 0 = 0 := by
  rw [shiftField_project_apply]; split_ifs <;> simp

lemma shiftField_apply_one (α β s : ℝ) (p : Plane) :
    (shiftField α β s ∘ project) p 1 = if project p ∈ column α β then s else 0 := by
  rw [shiftField_project_apply]; split_ifs <;> simp

/-- Membership of `project p` in the column depends only on `p 0`. -/
lemma project_mem_column_iff (α β : ℝ) (p q : Plane) (h : p 0 = q 0) :
    project p ∈ column α β ↔ project q ∈ column α β := by
  simp only [column, project, mem_setOf_eq, h]

/-- The field of a shift only depends on the first coordinate. -/
lemma shiftField_eq_of_apply_zero (α β s : ℝ) (p q : Plane) (h : p 0 = q 0) :
    (shiftField α β s ∘ project) p = (shiftField α β s ∘ project) q := by
  rw [shiftField_project_apply, shiftField_project_apply]
  simp only [project_mem_column_iff α β p q h]

/-- The translation by `u x`, projected, is the shift. -/
lemma project_add_shiftField (α β s : ℝ) (x : Plane) :
    project (x + (shiftField α β s ∘ project) x) = (Move.shift α β s).map (project x) := by
  rw [shiftField_project_apply]
  simp only [Move.map]
  by_cases h : project x ∈ column α β
  · simp only [h, if_true]
    ext
    · simp [project]
    · simp [project]
  · simp only [h, if_false, add_zero]

/-! ## Uniqueness -/

theorem shiftUniqueness : ShiftUniqueness := by
  intro α β s _ _ X hX
  filter_upwards [hX.solves] with x hx
  set u := shiftField α β s ∘ project with hu
  -- the first coordinate is constant
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, (X t x) 0 = x 0 := by
    intro t ht
    obtain ⟨hint, heq⟩ := hx t ht
    have := congrArg (fun v : Plane => v 0) heq
    simp only [PiLp.add_apply] at this
    have hc := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) hint
    simp only [EuclideanSpace.coe_proj] at hc
    rw [this, ← hc]
    have hz : ∀ τ, (u (X τ x)) 0 = 0 := fun τ => shiftField_apply_zero α β s _
    simp only [hz]; simp
  have hconst : ∀ τ ∈ Icc (0 : ℝ) 1, u (X τ x) = u x := fun τ hτ =>
    shiftField_eq_of_apply_zero α β s _ _ (h0 τ hτ)
  obtain ⟨_, heq⟩ := hx 1 ⟨zero_le_one, le_rfl⟩
  have hI : ∫ τ in (0 : ℝ)..1, u (X τ x) = u x := by
    have : ∫ τ in (0 : ℝ)..1, u (X τ x) = ∫ τ in (0 : ℝ)..1, u x := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le zero_le_one] at hτ
      exact hconst τ hτ
    rw [this]; simp
  rw [heq, hI]
  exact project_add_shiftField α β s x

/-! ## Flows of fields with constant trajectories -/

/-- A flow of a field `w` whose first coordinate vanishes and which depends only on the first
coordinate of the point moves every point by the constant velocity `w x` in time one. -/
lemma IsFlow.one_eq {w : Plane → Plane} {φ : ℝ → Plane → Plane} (hφ : IsFlow w φ)
    (h1 : ∀ y, w y 0 = 0) (h2 : ∀ y y', y 0 = y' 0 → w y = w y') (x : Plane) :
    φ 1 x = x + w x := by
  obtain ⟨hinit, hd⟩ := hφ
  set f : ℝ → Plane := fun t => φ t x with hf
  have hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (w (f t)) (Icc 0 1) t := fun t ht => hd x t ht
  -- the first coordinate is constant
  have hc0 : ∀ t ∈ Icc (0 : ℝ) 1, f t 0 = x 0 := by
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => f t 0) 0 (Icc 0 1) t := by
      intro t ht
      have := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        t (hd' t ht)
      have e : (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) (w (f t)) = 0 := by simp [h1]
      rw [e] at this
      exact this
    have := constant_of_derivWithin_zero (f := fun t => f t 0) (a := 0) (b := 1)
      (fun t ht => (hd0 t ht).differentiableWithinAt)
      (fun t ht => (hd0 t (Ico_subset_Icc_self ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t
        (Ico_subset_Icc_self ht)))
    intro t ht
    rw [this t ht]; simp [hf, hinit]
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, w (f t) = w x := fun t ht => h2 _ _ (by rw [hc0 t ht])
  -- the velocity is constant
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => f t - t • w x) 0 (Icc 0 1) t := by
    intro t ht
    have h3 : HasDerivWithinAt (fun t => f t - t • w x) (w (f t) - (1 : ℝ) • w x) (Icc 0 1) t :=
      (hd' t ht).sub ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).smul_const (w x))
    simpa [hw t ht] using h3
  have := constant_of_derivWithin_zero (f := fun t => f t - t • w x) (a := 0) (b := 1)
    (fun t ht => (hd2 t ht).differentiableWithinAt)
    (fun t ht => (hd2 t (Ico_subset_Icc_self ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t
      (Ico_subset_Icc_self ht))) 1 ⟨zero_le_one, le_rfl⟩
  have h0 : f 0 = x := hinit x
  simp only [h0, zero_smul, sub_zero, one_smul] at this
  exact sub_eq_iff_eq_add'.mp this |>.trans (add_comm _ _) |>.symm ▸ (sub_eq_iff_eq_add.mp this)

/-! ## Stability -/

/-- The indicator of the column in the first coordinate. -/
private def colInd (α β : ℝ) (a : ℝ) : ℝ :=
  if ∃ t ∈ Icc α β, (t : UnitAddCircle) = (a : UnitAddCircle) then 1 else 0

/-- The unit vector `(0, 1)`. -/
private def e₂ : Plane := WithLp.toLp 2 ![0, 1]

lemma shiftField_project_eq (α β s : ℝ) (p : Plane) :
    (shiftField α β s ∘ project) p = (colInd α β (p 0) * s) • e₂ := by
  rw [shiftField_project_apply]
  have : project p ∈ column α β ↔ ∃ t ∈ Icc α β, (t : UnitAddCircle) = (p 0 : UnitAddCircle) :=
    Iff.rfl
  unfold colInd
  by_cases h : ∃ t ∈ Icc α β, (t : UnitAddCircle) = (p 0 : UnitAddCircle)
  · simp only [this.2 h, h, if_true]
    ext i; fin_cases i <;> simp [e₂]
  · simp only [mt this.1 h, h, if_false]
    simp

/-- The mollified field of a shift: a function of the first coordinate, times `(0, 1)`. -/
private def shiftG (δ α β s : ℝ) (a : ℝ) : ℝ :=
  ∫ z, (bump δ).normed volume z * (colInd α β (a - z 0) * s)

lemma mollify_shift (δ α β s : ℝ) (y : Plane) :
    mollify δ (shiftField α β s ∘ project) y = shiftG δ α β s (y 0) • e₂ := by
  unfold mollify shiftG
  simp_rw [shiftField_project_eq, smul_smul]
  rw [integral_smul_const]
  simp

lemma bump_rOut {δ : ℝ} (hδ : 0 < δ) : (bump δ).rOut = δ := by simp [bump, hδ]

private lemma shiftG_eq {δ : ℝ} (hδ : 0 < δ) (α β s a c : ℝ)
    (h : ∀ a', |a' - a| < δ → colInd α β a' = c) : shiftG δ α β s a = c * s := by
  unfold shiftG
  have : ∀ z : Plane, (bump δ).normed volume z * (colInd α β (a - z 0) * s) =
      (bump δ).normed volume z * (c * s) := by
    intro z
    by_cases hz : (bump δ).normed volume z = 0
    · simp [hz]
    · have hz' : z ∈ Function.support ((bump δ).normed volume) := hz
      rw [ContDiffBump.support_normed_eq, bump_rOut hδ, Metric.mem_ball, dist_zero_right] at hz'
      have : |z 0| < δ := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le z 0) hz'
      rw [h (a - z 0) (by simpa using this)]
  simp_rw [this]
  rw [integral_mul_const, ContDiffBump.integral_normed, one_mul]

lemma mollify_shift_apply_zero (δ α β s : ℝ) (y : Plane) :
    mollify δ (shiftField α β s ∘ project) y 0 = 0 := by
  rw [mollify_shift]; simp [e₂]

lemma mollify_shift_eq (δ α β s : ℝ) (y y' : Plane) (h : y 0 = y' 0) :
    mollify δ (shiftField α β s ∘ project) y = mollify δ (shiftField α β s ∘ project) y' := by
  rw [mollify_shift, mollify_shift, h]

/-- Time-one map of a flow of the mollified field. -/
lemma isFlow_mollify_shift_one {δ α β s : ℝ} {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (shiftField α β s ∘ project)) φ) (x : Plane) :
    φ 1 x = x + shiftG δ α β s (x 0) • e₂ := by
  rw [hφ.one_eq (mollify_shift_apply_zero δ α β s) (mollify_shift_eq δ α β s) x, mollify_shift]

/-! ### The points near the edges of the column -/

private lemma coe_eq_coe_iff' (t a : ℝ) : (t : UnitAddCircle) = (a : UnitAddCircle) ↔ ∃ k : ℤ, a = t + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by simp at hn ⊢; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by simp; linarith⟩

private lemma dist_coe_le (t a : ℝ) : dist (t : UnitAddCircle) (a : UnitAddCircle) ≤ |t - a| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Points of the real line that project into the column. -/
private def InCol (α β a : ℝ) : Prop := ∃ k : ℤ, α + k ≤ a ∧ a ≤ β + k

private lemma colInd_eq (α β a : ℝ) : colInd α β a = if InCol α β a then 1 else 0 := by
  unfold colInd
  have : (∃ t ∈ Icc α β, (t : UnitAddCircle) = (a : UnitAddCircle)) ↔ InCol α β a := by
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨k, hk⟩ := (coe_eq_coe_iff' t a).1 h
      exact ⟨k, by linarith [ht.1], by linarith [ht.2]⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨a - k, ⟨by linarith, by linarith⟩, (coe_eq_coe_iff' _ _).2 ⟨k, by ring⟩⟩
  simp only [this]

private lemma colInd_cases (α β a : ℝ) : colInd α β a = 1 ∨ colInd α β a = 0 := by
  rw [colInd_eq]; split_ifs <;> simp

private lemma near_endpoint {α β x δ a a' : ℝ} (ha : |a - x| < δ) (ha' : |a' - x| < δ)
    (hF : InCol α β a) (hnF : ¬ InCol α β a') :
    ∃ k : ℤ, |x - (α + k)| < δ ∨ |x - (β + k)| < δ := by
  obtain ⟨k, h1, h2⟩ := hF
  rw [abs_lt] at ha ha'
  refine ⟨k, ?_⟩
  by_cases h3 : a' < α + k
  · left; rw [abs_lt]; constructor <;> linarith
  · by_cases h4 : β + k < a'
    · right; rw [abs_lt]; constructor <;> linarith
    · exact absurd ⟨k, by linarith, by linarith⟩ hnF

/-- The set of points of the torus whose first coordinate is within `δ` of `α` or of `β`. -/
private def nearEdges (α β δ : ℝ) : Set TwoTorus :=
  {z | z.1 ∈ Metric.closedBall (α : UnitAddCircle) δ ∪ Metric.closedBall (β : UnitAddCircle) δ}

private lemma volume_nearEdges (α β δ : ℝ) : volume (nearEdges α β δ) ≤ ENNReal.ofReal (4 * δ) := by
  have : nearEdges α β δ = (Metric.closedBall (α : UnitAddCircle) δ ∪
      Metric.closedBall (β : UnitAddCircle) δ) ×ˢ (univ : Set UnitAddCircle) := by
    ext z; simp [nearEdges]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  calc _ ≤ (volume (Metric.closedBall (α : UnitAddCircle) δ) +
        volume (Metric.closedBall (β : UnitAddCircle) δ)) * volume (univ : Set UnitAddCircle) :=
        mul_le_mul_left (measure_union_le _ _) _
    _ ≤ (ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ)) * 1 := by
        gcongr
        · rw [AddCircle.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        · rw [AddCircle.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        · simp [AddCircle.measure_univ]
    _ = ENNReal.ofReal (4 * δ) := by
        rw [mul_one]
        by_cases hδ : 0 ≤ δ
        · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
        · have h1 : 2 * δ ≤ 0 := by linarith [not_le.1 hδ]
          have h2 : 4 * δ ≤ 0 := by linarith [not_le.1 hδ]
          simp [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2]

private lemma measurableSet_nearEdges (α β δ : ℝ) : MeasurableSet (nearEdges α β δ) :=
  (measurable_fst (measurableSet_closedBall.union measurableSet_closedBall))

/-- If the point is not near the edges of the column, then the column indicator is constant on
the `δ`-neighborhood of its first coordinate. -/
private lemma colInd_locally_const {α β δ : ℝ} {z : TwoTorus} (hz : z ∉ nearEdges α β δ) (x0 : ℝ)
    (hx : (x0 : UnitAddCircle) = z.1) :
    ∃ c, ∀ a', |a' - x0| < δ → colInd α β a' = c := by
  by_contra hcon
  push Not at hcon
  have hn : ∀ c, ∃ a', |a' - x0| < δ ∧ colInd α β a' ≠ c := hcon
  obtain ⟨a, ha, ha1⟩ := hn 0
  obtain ⟨a', ha', ha'1⟩ := hn 1
  have h1 : InCol α β a := by
    by_contra h; apply ha1; rw [colInd_eq]; simp [h]
  have h0 : ¬ InCol α β a' := by
    intro h; apply ha'1; rw [colInd_eq]; simp [h]
  obtain ⟨k, hk⟩ := near_endpoint (α := α) (β := β) (x := x0) (δ := δ) ha ha' h1 h0
  apply hz
  have cast : ∀ γ : ℝ, ((γ + k : ℝ) : UnitAddCircle) = (γ : UnitAddCircle) := fun γ => by
    rw [AddCircle.coe_add]
    have : ((k : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
    rw [this, add_zero]
  show z.1 ∈ Metric.closedBall (α : UnitAddCircle) δ ∪ Metric.closedBall (β : UnitAddCircle) δ
  rw [← hx]
  rcases hk with hk | hk
  · left
    rw [Metric.mem_closedBall, ← cast α]
    exact (dist_coe_le _ _).trans hk.le
  · right
    rw [Metric.mem_closedBall, ← cast β]
    exact (dist_coe_le _ _).trans hk.le

/-! ## Stability -/

theorem shiftStability : ShiftStability := by
  intro α β s _ _ η hη
  refine ⟨η / 4, by positivity, fun δ hδ φ hφ => ?_⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  set S := {x | x ∈ unitCell ∧ η ≤ dist (project (φ 1 x))
    ((fun x => (Move.shift α β s).map (project x)) x)} with hS
  have hsub : S ⊆ project ⁻¹' nearEdges α β δ ∩ cellAt 0 := by
    intro x hx
    refine ⟨?_, by simpa [cellAt] using hx.1⟩
    by_contra hnot
    obtain ⟨c, hc⟩ := colInd_locally_const (α := α) (β := β) (δ := δ) hnot (x 0) rfl
    have hc0 : colInd α β (x 0) = c := hc _ (by simpa using hδ0)
    have h1 : φ 1 x = x + (shiftField α β s ∘ project) x := by
      rw [isFlow_mollify_shift_one hφ, shiftG_eq hδ0 α β s (x 0) c hc, shiftField_project_eq, hc0]
    have h2 : project (φ 1 x) = (Move.shift α β s).map (project x) := by
      rw [h1]; exact project_add_shiftField α β s x
    have := hx.2
    simp only [h2, dist_self] at this
    linarith
  have hfin : volume (project ⁻¹' nearEdges α β δ ∩ cellAt 0) ≠ ⊤ := by
    rw [volume_lift_inter_cellAt (measurableSet_nearEdges α β δ)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_nearEdges α β δ)
  calc volume.real S ≤ volume.real (project ⁻¹' nearEdges α β δ ∩ cellAt 0) :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ ≤ 4 * δ := by
        rw [Measure.real, volume_lift_inter_cellAt (measurableSet_nearEdges α β δ)]
        exact ENNReal.toReal_le_of_le_ofReal (by linarith) (volume_nearEdges α β δ)
    _ ≤ η := by linarith

end Superexponential.Ambrosio
