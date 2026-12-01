import Superexponential.TurnFlowTorus

/-!
# The regular Lagrangian flow of the turn field

The flow `turnFlow` of `TurnFlowDefs` is a regular Lagrangian flow of the field of a turn, whose
time-one map is the turn. The solution of the integral equation, the measurability, the continuity
in time and the time-one map are proved here; the compression of Lebesgue measure is the hypothesis
`TurnFlowCompression`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnFlow

/-- `toPlane` as a continuous linear map. -/
def toPlaneL : ℝ × ℝ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := toPlane
      map_add' := fun a b => by ext i; fin_cases i <;> simp [toPlane]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [toPlane] }

theorem toPlaneL_apply (d : ℝ × ℝ) : toPlaneL d = toPlane d := rfl

theorem continuous_toPlane : Continuous toPlane := toPlaneL.continuous

theorem measurable_wrapCentered : Measurable wrapCentered :=
  measurable_id.sub ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
    (Int.measurable_floor.comp (measurable_id.add_const _)))

theorem measurable_supNorm : Measurable supNorm :=
  (measurable_fst.abs).max (measurable_snd.abs)

theorem measurable_squareAngle : Measurable squareAngle := by
  unfold squareAngle
  have hs := measurable_supNorm
  refine Measurable.ite (measurableSet_lt measurable_snd.abs measurable_fst.abs) ?_ ?_
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_snd.div hs) (measurable_const.sub (measurable_snd.div hs))
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_const.sub (measurable_fst.div hs)) (measurable_const.add (measurable_fst.div hs))

theorem measurable_centeredTurnFlow (ℓ : ℝ) (ccw : Bool) (t : ℝ) :
    Measurable (centeredTurnFlow ℓ ccw t) := by
  unfold centeredTurnFlow
  refine Measurable.ite (measurableSet_lt measurable_supNorm measurable_const) ?_ measurable_id
  exact measurable_supNorm.smul (continuous_squarePath.measurable.comp
    (measurable_squareAngle.add_const _))

theorem measurable_centeredField (ℓ : ℝ) (ccw : Bool) : Measurable (centeredField ℓ ccw) := by
  unfold centeredField
  refine Measurable.ite (measurableSet_lt measurable_supNorm measurable_const) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_snd.abs measurable_fst.abs) ?_ ?_
  · exact measurable_const.prodMk (measurable_const.mul (measurable_fst.const_mul 2))
  · exact (measurable_const.mul (measurable_snd.const_mul 2).neg).prodMk measurable_const


/-- The centered coordinates of a point of the plane. -/
def cen (a₁ a₂ ℓ : ℝ) (x : Plane) : ℝ × ℝ := centered (turnCenter a₁ a₂ ℓ) (project x)

theorem cen_eq (a₁ a₂ ℓ : ℝ) (x : Plane) :
    cen a₁ a₂ ℓ x = (wrapCentered (x 0 - (a₁ + ℓ / 2)), wrapCentered (x 1 - (a₂ + ℓ / 2))) :=
  centered_turnCenter a₁ a₂ ℓ x

theorem measurable_cen (a₁ a₂ ℓ : ℝ) : Measurable (cen a₁ a₂ ℓ) := by
  have h0 : Measurable fun x : Plane => x 0 := (by fun_prop : Continuous fun x : Plane => x 0).measurable
  have h1 : Measurable fun x : Plane => x 1 := (by fun_prop : Continuous fun x : Plane => x 1).measurable
  have : cen a₁ a₂ ℓ = fun x => (wrapCentered (x 0 - (a₁ + ℓ / 2)), wrapCentered (x 1 - (a₂ + ℓ / 2))) :=
    funext (cen_eq a₁ a₂ ℓ)
  rw [this]
  exact (measurable_wrapCentered.comp (h0.sub_const _)).prodMk
    (measurable_wrapCentered.comp (h1.sub_const _))

/-- The centered cell `[-1/2, 1/2)²`. -/
def InCell (y : ℝ × ℝ) : Prop :=
  y.1 ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧ y.2 ∈ Ico (-(1 / 2) : ℝ) (1 / 2)

theorem inCell_cen (a₁ a₂ ℓ : ℝ) (x : Plane) : InCell (cen a₁ a₂ ℓ x) := by
  rw [cen_eq]; exact ⟨wrapCentered_mem _, wrapCentered_mem _⟩

theorem inCell_centeredTurnFlow {ℓ : ℝ} (hℓ : ℓ ≤ 1) (ccw : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ} (hy : InCell y) :
    InCell (centeredTurnFlow ℓ ccw t y) := by
  by_cases h : supNorm y < ℓ / 2
  · have hs := supNorm_centeredTurnFlow (ℓ := ℓ) (ccw := ccw) ht y
    have h1 := abs_fst_le_supNorm (centeredTurnFlow ℓ ccw t y)
    have h2 := abs_snd_le_supNorm (centeredTurnFlow ℓ ccw t y)
    rw [hs] at h1 h2
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [centeredTurnFlow_of_le (not_lt.mp h)]; exact hy

theorem turnFlow_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) (t : ℝ) (x : Plane) :
    turnFlow a₁ a₂ ℓ ccw t x =
      x + toPlane (centeredTurnFlow ℓ ccw t (cen a₁ a₂ ℓ x) - cen a₁ a₂ ℓ x) := rfl

theorem cen_turnFlow {a₁ a₂ ℓ : ℝ} (hℓ : ℓ ≤ 1) (ccw : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Plane) :
    cen a₁ a₂ ℓ (turnFlow a₁ a₂ ℓ ccw t x) = centeredTurnFlow ℓ ccw t (cen a₁ a₂ ℓ x) := by
  have hc := inCell_centeredTurnFlow hℓ ccw ht (inCell_cen a₁ a₂ ℓ x)
  set y := cen a₁ a₂ ℓ x with hy
  set Y := centeredTurnFlow ℓ ccw t y
  have key := centered_turnCenter_add a₁ a₂ ℓ x (Y - y)
  have e1 : wrapCentered (x 0 - (a₁ + ℓ / 2)) = y.1 := (congrArg Prod.fst (cen_eq a₁ a₂ ℓ x)).symm
  have e2 : wrapCentered (x 1 - (a₂ + ℓ / 2)) = y.2 := (congrArg Prod.snd (cen_eq a₁ a₂ ℓ x)).symm
  rw [e1, e2] at key
  have f1 : y.1 + (Y - y).1 = Y.1 := by simp
  have f2 : y.2 + (Y - y).2 = Y.2 := by simp
  have := key (by rw [f1]; exact hc.1) (by rw [f2]; exact hc.2)
  unfold cen
  rw [turnFlow_eq]
  rw [this, f1, f2]

/-- The turn field in centered coordinates. -/
theorem turnField_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) (z : TwoTorus) :
    turnField a₁ a₂ ℓ ccw z = toPlane (centeredField ℓ ccw (centered (turnCenter a₁ a₂ ℓ) z)) := by
  unfold turnField centeredField supNorm toPlane
  simp only
  split_ifs <;> ext i <;> fin_cases i <;> simp


theorem field_along {a₁ a₂ ℓ : ℝ} (hℓ : ℓ ≤ 1) (ccw : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Plane) :
    (turnField a₁ a₂ ℓ ccw ∘ project) (turnFlow a₁ a₂ ℓ ccw t x) =
      toPlane (centeredField ℓ ccw (centeredTurnFlow ℓ ccw t (cen a₁ a₂ ℓ x))) := by
  change turnField a₁ a₂ ℓ ccw (project (turnFlow a₁ a₂ ℓ ccw t x)) = _
  rw [turnField_eq]
  exact congrArg (fun y => toPlane (centeredField ℓ ccw y)) (cen_turnFlow hℓ ccw ht x)

theorem norm_toPlane_le (d : ℝ × ℝ) : ‖toPlane d‖ ≤ ‖toPlaneL‖ * ‖d‖ :=
  toPlaneL.le_opNorm d

theorem norm_centeredField_le {ℓ : ℝ} (hℓ : ℓ ≤ 1) (ccw : Bool) (y : ℝ × ℝ) :
    ‖centeredField ℓ ccw y‖ ≤ 1 := by
  unfold centeredField
  by_cases h : supNorm y < ℓ / 2
  · simp only [if_pos h]
    have h1 := abs_fst_le_supNorm y
    have h2 := abs_snd_le_supNorm y
    rw [Prod.norm_def]
    refine max_le ?_ ?_ <;> split_ifs <;> simp only [Real.norm_eq_abs] <;>
      cases ccw <;> simp [abs_mul] <;> linarith
  · simp only [if_neg h]; simp

theorem countable_exceptional (ccw : Bool) (a : ℝ) :
    {τ : ℝ | ∃ k : ℤ, a + angleShift ccw τ = 2 * k + 1}.Countable := by
  refine (Set.countable_range (fun k : ℤ => if ccw then ((2 * k + 1) - a) / 2 else (a - (2 * k + 1)) / 2)).mono ?_
  rintro τ ⟨k, hk⟩
  refine ⟨k, ?_⟩
  unfold angleShift at hk
  cases ccw <;> simp only [if_true, Bool.false_eq_true, if_false] at hk ⊢ <;> linarith

/-- The integral equation along every trajectory. -/
theorem solves_all {a₁ a₂ ℓ : ℝ} (hℓ : ℓ ≤ 1) (ccw : Bool) (x : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (turnField a₁ a₂ ℓ ccw ∘ project) (turnFlow a₁ a₂ ℓ ccw τ x))
        volume 0 t ∧
      turnFlow a₁ a₂ ℓ ccw t x = x + ∫ τ in (0 : ℝ)..t,
        (turnField a₁ a₂ ℓ ccw ∘ project) (turnFlow a₁ a₂ ℓ ccw τ x) := by
  intro t ht
  set y := cen a₁ a₂ ℓ x with hy
  let g' : ℝ → Plane := fun τ => toPlane (centeredField ℓ ccw (centeredTurnFlow ℓ ccw τ y))
  have hmeas : Measurable g' := by
    refine continuous_toPlane.measurable.comp ((measurable_centeredField ℓ ccw).comp ?_)
    exact (continuous_centeredTurnFlow ℓ ccw y).measurable
  have hint : IntervalIntegrable g' volume 0 t := by
    refine (intervalIntegrable_const (c := ‖toPlaneL‖)).mono_fun' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun τ => ?_
    have h1 := norm_toPlane_le (centeredField ℓ ccw (centeredTurnFlow ℓ ccw τ y))
    have h2 := norm_centeredField_le hℓ ccw (centeredTurnFlow ℓ ccw τ y)
    calc ‖g' τ‖ ≤ _ := h1
      _ ≤ ‖toPlaneL‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖toPlaneL‖ := mul_one _
  have heq : ∀ τ ∈ Icc (0 : ℝ) 1,
      (turnField a₁ a₂ ℓ ccw ∘ project) (turnFlow a₁ a₂ ℓ ccw τ x) = g' τ :=
    fun τ hτ => field_along hℓ ccw hτ x
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hcongr : ∫ τ in (0 : ℝ)..t, (turnField a₁ a₂ ℓ ccw ∘ project) (turnFlow a₁ a₂ ℓ ccw τ x) =
      ∫ τ in (0 : ℝ)..t, g' τ :=
    intervalIntegral.integral_congr fun τ hτ => heq τ (hsub hτ)
  refine ⟨hint.congr ?_, ?_⟩
  · exact fun τ hτ => (heq τ (hsub (uIoc_subset_uIcc hτ))).symm
  · rw [hcongr]
    set f : ℝ → Plane := fun s => turnFlow a₁ a₂ ℓ ccw s x with hf
    have hc : ContinuousOn f (Icc 0 t) := by
      refine Continuous.continuousOn ?_
      have : f = fun s => x + toPlane (centeredTurnFlow ℓ ccw s y - y) := rfl
      rw [this]
      exact continuous_const.add (continuous_toPlane.comp
        ((continuous_centeredTurnFlow ℓ ccw y).sub continuous_const))
    have hd : ∀ τ ∈ Ioo 0 t \ {τ | ∃ k : ℤ, squareAngle y + angleShift ccw τ = 2 * k + 1},
        HasDerivAt f (g' τ) τ := by
      rintro τ ⟨hτ, hτE⟩
      have hk : ∀ k : ℤ, squareAngle y + angleShift ccw τ ≠ 2 * k + 1 :=
        fun k hk => hτE ⟨k, hk⟩
      have h1 := (hasDerivAt_centeredTurnFlow (ℓ := ℓ) (ccw := ccw) (y := y)
        ⟨hτ.1, hτ.2.trans_le ht.2⟩ hk).sub_const y
      have h2 := toPlaneL.hasFDerivAt.comp_hasDerivAt τ h1
      have h3 := h2.const_add x
      exact h3
    have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f g' ht.1
      (countable_exceptional ccw (squareAngle y)) hc hd hint
    rw [this]
    have f0 : f 0 = x := by
      change turnFlow a₁ a₂ ℓ ccw 0 x = x
      rw [turnFlow_eq, centeredTurnFlow_zero, sub_self]
      ext i; fin_cases i <;> simp [toPlane]
    rw [f0]; abel


theorem measurable_turnFlow (a₁ a₂ ℓ : ℝ) (ccw : Bool) (t : ℝ) :
    Measurable (turnFlow a₁ a₂ ℓ ccw t) := by
  have : turnFlow a₁ a₂ ℓ ccw t =
      fun x => x + toPlane (centeredTurnFlow ℓ ccw t (cen a₁ a₂ ℓ x) - cen a₁ a₂ ℓ x) :=
    funext (turnFlow_eq a₁ a₂ ℓ ccw t)
  rw [this]
  exact measurable_id.add (continuous_toPlane.measurable.comp
    (((measurable_centeredTurnFlow ℓ ccw t).comp (measurable_cen a₁ a₂ ℓ)).sub
      (measurable_cen a₁ a₂ ℓ)))

theorem continuous_turnFlow_time (a₁ a₂ ℓ : ℝ) (ccw : Bool) (x : Plane) :
    Continuous fun t => turnFlow a₁ a₂ ℓ ccw t x := by
  have : (fun t => turnFlow a₁ a₂ ℓ ccw t x) = fun t =>
      x + toPlane (centeredTurnFlow ℓ ccw t (cen a₁ a₂ ℓ x) - cen a₁ a₂ ℓ x) :=
    funext fun t => turnFlow_eq a₁ a₂ ℓ ccw t x
  rw [this]
  exact continuous_const.add (continuous_toPlane.comp
    ((continuous_centeredTurnFlow ℓ ccw _).sub continuous_const))

theorem centered_coe (c : ℝ × ℝ) (u v : ℝ) :
    centered (((c.1 : ℝ) : UnitAddCircle), ((c.2 : ℝ) : UnitAddCircle))
      ((u : UnitAddCircle), (v : UnitAddCircle)) = (wrapCentered (u - c.1), wrapCentered (v - c.2)) := by
  unfold centered
  simp only
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, equivIco_coe, equivIco_coe]

theorem wrapCentered_congr {a b : ℝ} (h : (a : UnitAddCircle) = (b : UnitAddCircle)) :
    wrapCentered a = wrapCentered b := by
  rw [← equivIco_coe, ← equivIco_coe, h]

theorem mem_square_iff {a₁ a₂ ℓ : ℝ} (hℓ1 : ℓ ≤ 1) (z : TwoTorus) :
    z ∈ square a₁ a₂ ℓ ↔ supNorm (centered (turnCenter a₁ a₂ ℓ) z) < ℓ / 2 := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ q : ℝ × ℝ, ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle)) = z := by
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective z.1
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective z.2
    exact ⟨(u, v), Prod.ext hu hv⟩
  have hc := centered_coe (a₁ + ℓ / 2, a₂ + ℓ / 2) u v
  change centered (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle)) _ = _ at hc
  unfold turnCenter
  simp only
  rw [hc]
  unfold supNorm
  simp only [max_lt_iff]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have e1 : (p : UnitAddCircle) = (u : UnitAddCircle) := congrArg Prod.fst he
    have e2 : (q : UnitAddCircle) = (v : UnitAddCircle) := congrArg Prod.snd he
    have f1 : wrapCentered (u - (a₁ + ℓ / 2)) = p - (a₁ + ℓ / 2) := by
      rw [← wrapCentered_congr (a := p - (a₁ + ℓ / 2)) (b := u - (a₁ + ℓ / 2)) (by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, e1])]
      exact wrapCentered_of_mem ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
    have f2 : wrapCentered (v - (a₂ + ℓ / 2)) = q - (a₂ + ℓ / 2) := by
      rw [← wrapCentered_congr (a := q - (a₂ + ℓ / 2)) (b := v - (a₂ + ℓ / 2)) (by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, e2])]
      exact wrapCentered_of_mem ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩
    rw [f1, f2]
    exact ⟨abs_lt.mpr ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩,
      abs_lt.mpr ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩⟩
  · rintro ⟨h1, h2⟩
    have a1 := abs_lt.mp h1
    have a2 := abs_lt.mp h2
    refine ⟨(a₁ + ℓ / 2 + wrapCentered (u - (a₁ + ℓ / 2)),
      a₂ + ℓ / 2 + wrapCentered (v - (a₂ + ℓ / 2))), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, ?_⟩
    simp only [AddCircle.coe_add, coe_wrapCentered, AddCircle.coe_sub]
    ext <;> simp


theorem project_add_toPlane (x : Plane) (d : ℝ × ℝ) :
    project (x + toPlane d) = project x + ((d.1 : UnitAddCircle), (d.2 : UnitAddCircle)) :=
  Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)

theorem coe_cen_fst (a₁ a₂ ℓ : ℝ) (x : Plane) :
    (((cen a₁ a₂ ℓ x).1 : ℝ) : UnitAddCircle) = (project x).1 - (turnCenter a₁ a₂ ℓ).1 := by
  rw [cen_eq]
  simp only
  rw [coe_wrapCentered, AddCircle.coe_sub]; rfl

theorem coe_cen_snd (a₁ a₂ ℓ : ℝ) (x : Plane) :
    (((cen a₁ a₂ ℓ x).2 : ℝ) : UnitAddCircle) = (project x).2 - (turnCenter a₁ a₂ ℓ).2 := by
  rw [cen_eq]
  simp only
  rw [coe_wrapCentered, AddCircle.coe_sub]; rfl

/-- At time one the flow is the turn. -/
theorem project_turnFlow_one {a₁ a₂ ℓ : ℝ} (hℓ1 : ℓ ≤ 1) (ccw : Bool) (x : Plane) :
    project (turnFlow a₁ a₂ ℓ ccw 1 x) = (Move.turn a₁ a₂ ℓ ccw).map (project x) := by
  have hsq := mem_square_iff (a₁ := a₁) (a₂ := a₂) hℓ1 (project x)
  by_cases h : project x ∈ square a₁ a₂ ℓ
  · have hs : supNorm (cen a₁ a₂ ℓ x) < ℓ / 2 := hsq.mp h
    simp only [Move.map, if_pos h]
    rw [turnFlow_eq, project_add_toPlane, centeredTurnFlow_one ccw hs]
    have h1 := coe_cen_fst a₁ a₂ ℓ x
    have h2 := coe_cen_snd a₁ a₂ ℓ x
    set y := cen a₁ a₂ ℓ x
    set z := project x
    have c1 : z.1 = (turnCenter a₁ a₂ ℓ).1 + (y.1 : UnitAddCircle) := by rw [h1]; abel
    have c2 : z.2 = (turnCenter a₁ a₂ ℓ).2 + (y.2 : UnitAddCircle) := by rw [h2]; abel
    cases ccw
    · refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, quarterTurn, Bool.false_eq_true, if_false, AddCircle.coe_sub,
          Prod.fst_sub, Prod.snd_sub]
        rw [c1, c2]; simp only [turnCenter]; abel
      · simp only [Prod.snd_add, quarterTurn, Bool.false_eq_true, if_false, AddCircle.coe_sub,
          Prod.fst_sub, Prod.snd_sub, AddCircle.coe_neg]
        rw [c1, c2]; simp only [turnCenter]; abel
    · refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, quarterTurn, if_true, AddCircle.coe_sub, AddCircle.coe_neg,
          Prod.fst_sub, Prod.snd_sub]
        rw [c1, c2]; simp only [turnCenter]; abel
      · simp only [Prod.snd_add, quarterTurn, if_true, AddCircle.coe_sub, AddCircle.coe_neg,
          Prod.fst_sub, Prod.snd_sub]
        rw [c1, c2]; simp only [turnCenter]; abel
  · have hs : ¬ supNorm (cen a₁ a₂ ℓ x) < ℓ / 2 := fun hh => h (hsq.mpr hh)
    simp only [Move.map, if_neg h]
    rw [turnFlow_eq, centeredTurnFlow_of_le (not_lt.mp hs), sub_self]
    have : toPlane (0 : ℝ × ℝ) = 0 := by ext i; fin_cases i <;> simp [toPlane]
    rw [this, add_zero]

end Superexponential.TurnFlow

namespace Superexponential

open TurnFlow

/-- The flow of the turn field is a regular Lagrangian flow whose time-one map is the turn,
assuming the compression of Lebesgue measure by the flow (`TurnFlowCompression`). -/
theorem turnFieldFlow_of_compression (H : TurnFlowCompression) : TurnFieldFlow := by
  intro a₁ a₂ ℓ ccw hℓ hℓ1
  refine ⟨turnFlow a₁ a₂ ℓ ccw, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun t _ => measurable_turnFlow a₁ a₂ ℓ ccw t
  · exact fun x => (continuous_turnFlow_time a₁ a₂ ℓ ccw x).continuousOn
  · exact Filter.Eventually.of_forall fun x => solves_all hℓ1 ccw x
  · refine ⟨fun _ => univ, fun _ => 9, monotone_const, fun _ => MeasurableSet.univ,
      iUnion_const _, fun _ => by simp, ?_⟩
    intro _ t ht
    rw [Measure.restrict_univ, Measure.le_iff]
    intro B hB
    rw [Measure.map_apply (measurable_turnFlow a₁ a₂ ℓ ccw t) hB, Measure.smul_apply,
      smul_eq_mul]
    exact H a₁ a₂ ℓ ccw hℓ hℓ1 t ht B hB
  · exact Filter.Eventually.of_forall fun x => project_turnFlow_one hℓ1 ccw x

end Superexponential
