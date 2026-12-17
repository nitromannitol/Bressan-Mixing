import TwoThirds.FlowSlideFlow4

/-!
# Lemma A.1 for the slide: the regular Lagrangian flow (tex 445-449)

The flow `FlowSlide_flow` stays in its cell (`FlowSlide_cen_flow`), so along a trajectory the field
is the local velocity `FlowSlide_vel` at the local position (`FlowSlide_field_along`). For `p` whose
local point lies in `G` or outside the rectangle, the trajectory solves the integral equation
(`FlowSlide_solves`, from `FlowSlide_ode`); the other points form a null set (`FlowSlide_bad_null`).
With the compression bound this makes the flow regular Lagrangian (`FlowSlide_isFlow`), and with
card 05 gives `lemma_A_1_slide`.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

open Superexponential (TwoTorus Plane project pl)
open Superexponential.TurnFlow (toPlane cen)
open Superexponential.TurnFlowPlane (E K)

section
variable {x y W h a : ℝ} {cw : Bool}

theorem FlowSlide_cen_flow (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (t : ℝ)
    (p : Plane) : cen x y 1 (FlowSlide_flow x y W h a cw t p) =
      FlowSlide_Yc W h a (FlowSlide_sg cw * t) (cen x y 1 p) := by
  have hc := FlowSlide_Yc_cell hW1 hh1 ha hh (FlowSlide_sg cw * t)
    (Superexponential.TurnFlow.inCell_cen x y 1 p)
  set q := cen x y 1 p with hq
  set Y := FlowSlide_Yc W h a (FlowSlide_sg cw * t) q with hY
  have key := Superexponential.TurnFlow.centered_turnCenter_add x y 1 p (Y - q)
  have e1 : Superexponential.TurnFlow.wrapCentered (p 0 - (x + 1 / 2)) = q.1 :=
    (congrArg Prod.fst (Superexponential.TurnFlow.cen_eq x y 1 p)).symm
  have e2 : Superexponential.TurnFlow.wrapCentered (p 1 - (y + 1 / 2)) = q.2 :=
    (congrArg Prod.snd (Superexponential.TurnFlow.cen_eq x y 1 p)).symm
  rw [e1, e2] at key
  have f1 : q.1 + (Y - q).1 = Y.1 := by simp
  have f2 : q.2 + (Y - q).2 = Y.2 := by simp
  have := key (by rw [f1]; exact hc.1) (by rw [f2]; exact hc.2)
  show cen x y 1 (p + toPlane (Y - q)) = Y
  unfold cen
  rw [this, f1, f2]

/-- Along a trajectory the field is the local velocity at the local position. -/
theorem FlowSlide_field_along (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (t : ℝ)
    (p : Plane) : (slideField x y W h a cw ∘ project) (FlowSlide_flow x y W h a cw t p) =
      toPlane (FlowSlide_vel W h a (FlowSlide_sg cw)
        (FlowSlide_X W h a (FlowSlide_sg cw * t) (cen x y 1 p + FlowSlide_h0))) := by
  change slideField x y W h a cw (project (FlowSlide_flow x y W h a cw t p)) = _
  unfold slideField
  rw [FlowSlide_loc1 (x := x) (y := y), FlowSlide_loc2 (x := x) (y := y),
    FlowSlide_cen_flow hW1 hh1 ha hh]
  have hZ : ((FlowSlide_Yc W h a (FlowSlide_sg cw * t) (cen x y 1 p)).1 + 1 / 2,
      (FlowSlide_Yc W h a (FlowSlide_sg cw * t) (cen x y 1 p)).2 + 1 / 2) =
      FlowSlide_X W h a (FlowSlide_sg cw * t) (cen x y 1 p + FlowSlide_h0) := by
    unfold FlowSlide_Yc
    generalize FlowSlide_X W h a (FlowSlide_sg cw * t) (cen x y 1 p + FlowSlide_h0) = Z
    simp [FlowSlide_h0]
  rw [hZ]
  rfl

theorem FlowSlide_field_le (ha : 0 < a) (hh : 0 < h) (z : TwoTorus) :
    ‖slideField x y W h a cw z‖ ≤ 2 * a + 2 * h :=
  (FlowSlide_norm_pair _ _).trans (add_le_add
    (FlowSlide_c0_le (Superexponential.abs_sigma cw) ha.le _)
    (FlowSlide_c1_le (Superexponential.abs_sigma cw) hh.le _))

theorem FlowSlide_toPlane_zero : toPlane (0 : ℝ × ℝ) = 0 := by
  ext i; fin_cases i <;> simp [toPlane]

/-- The integral equation along the trajectory of a point whose local point is in `G` or outside
the rectangle. -/
theorem FlowSlide_solves (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) (p : Plane)
    (hp : cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_G W h a ∨
      cen x y 1 p + FlowSlide_h0 ∉ FlowSlide_box W h) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (slideField x y W h a cw ∘ project)
        (FlowSlide_flow x y W h a cw τ p)) volume 0 t ∧
      FlowSlide_flow x y W h a cw t p = p + ∫ τ in (0 : ℝ)..t,
        (slideField x y W h a cw ∘ project) (FlowSlide_flow x y W h a cw τ p) := by
  intro t ht
  have hs0 : FlowSlide_sg cw ≠ 0 := by unfold FlowSlide_sg; split_ifs <;> norm_num
  set g' : ℝ → Plane := fun τ => (slideField x y W h a cw ∘ project)
    (FlowSlide_flow x y W h a cw τ p) with hg'
  have hmeas : Measurable g' :=
    ((FlowSlide_measField x y W h a cw).comp Superexponential.measurable_project).comp
      (FlowSlide_contFlow ha hh p).measurable
  have hint : IntervalIntegrable g' volume 0 t := by
    refine (intervalIntegrable_const (c := 2 * a + 2 * h)).mono_fun' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun τ => FlowSlide_field_le ha hh _
  refine ⟨hint, ?_⟩
  set f : ℝ → Plane := fun τ => FlowSlide_flow x y W h a cw τ p with hf
  have hc : ContinuousOn f (Icc 0 t) := (FlowSlide_contFlow ha hh p).continuousOn
  have hfe : ∀ τ, f τ = p + toPlane (FlowSlide_X W h a (FlowSlide_sg cw * τ)
      (cen x y 1 p + FlowSlide_h0) - FlowSlide_h0 - cen x y 1 p) := fun τ => rfl
  have hge : ∀ τ, g' τ = toPlane (FlowSlide_vel W h a (FlowSlide_sg cw)
      (FlowSlide_X W h a (FlowSlide_sg cw * τ) (cen x y 1 p + FlowSlide_h0))) :=
    fun τ => FlowSlide_field_along hW1 hh1 ha hh τ p
  have f0 : f 0 = p := by
    have hX0 : FlowSlide_X W h a (FlowSlide_sg cw * 0) (cen x y 1 p + FlowSlide_h0) =
        cen x y 1 p + FlowSlide_h0 := by
      rw [mul_zero]
      rcases hp with hG | hout
      · exact FlowSlide_X_zero ha hh hG
      · exact FlowSlide_X_out hout
    rw [hfe, hX0, add_sub_cancel_right, sub_self, FlowSlide_toPlane_zero, add_zero]
  obtain ⟨E', hE, hd⟩ : ∃ E' : Set ℝ, E'.Countable ∧ ∀ τ ∉ E', HasDerivAt f (g' τ) τ := by
    rcases hp with hG | hout
    · obtain ⟨E', hE, hd⟩ := FlowSlide_ode ha hh hs0 hG
      refine ⟨E', hE, fun τ hτ => ?_⟩
      have h1 := ((hd τ hτ).sub_const FlowSlide_h0).sub_const (cen x y 1 p)
      have h2 := Superexponential.TurnFlow.toPlaneL.hasFDerivAt.comp_hasDerivAt τ h1
      have h3 := h2.const_add p
      rw [hge]
      exact h3
    · refine ⟨∅, countable_empty, fun τ _ => ?_⟩
      have hX : ∀ τ', FlowSlide_X W h a (FlowSlide_sg cw * τ') (cen x y 1 p + FlowSlide_h0) =
          cen x y 1 p + FlowSlide_h0 := fun τ' => FlowSlide_X_out hout
      have hk : 0 < a / h := div_pos ha hh
      have hv : FlowSlide_vel W h a (FlowSlide_sg cw) (cen x y 1 p + FlowSlide_h0) = 0 := by
        unfold FlowSlide_vel
        rw [FlowSlide_c0_zero hk _ hout, FlowSlide_c1_zero hk _ hout]
        rfl
      have hfc : f = fun _ => p := funext fun τ' => by
        rw [hfe, hX, add_sub_cancel_right, sub_self, FlowSlide_toPlane_zero, add_zero]
      rw [hge, hX, hv, FlowSlide_toPlane_zero, hfc]
      exact hasDerivAt_const τ p
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f g' ht.1 hE hc
    (fun τ hτ => hd τ hτ.2) hint
  rw [this, f0]
  abel

/-- The points whose local point is in the rectangle but not in `G` form a null set. -/
theorem FlowSlide_bad_null (ha : 0 < a) (hh : 0 < h) :
    volume {p : Plane | cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h \ FlowSlide_G W h a} =
      0 := by
  have hS0 : volume ((· + FlowSlide_h0) ⁻¹' (FlowSlide_box W h \ FlowSlide_G W h a)) = 0 := by
    rw [measure_preimage_add_right]; exact FlowSlide_G_null ha hh
  have e : {p : Plane | cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h \ FlowSlide_G W h a} =
      ⋃ n, ({p : Plane | cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h \ FlowSlide_G W h a} ∩
        K x y 1 n) := by
    rw [← inter_iUnion, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  rw [e]
  refine measure_iUnion_null fun n => measure_mono_null
    (t := E x y 1 n ⁻¹' ((· + FlowSlide_h0) ⁻¹' (FlowSlide_box W h \ FlowSlide_G W h a))) ?_ ?_
  · rintro p ⟨hp, hK⟩
    have hE := Superexponential.TurnFlowPlane.centered_eq_E x y 1 hK
    simp only [mem_setOf_eq, cen] at hp
    rw [hE] at hp
    exact hp
  · rw [(Superexponential.TurnFlowPlane.E_preserves x y 1 n).measure_preimage_equiv]
    exact hS0

theorem FlowSlide_ae_solves (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) :
    ∀ᵐ p : Plane, ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (slideField x y W h a cw ∘ project)
        (FlowSlide_flow x y W h a cw τ p)) volume 0 t ∧
      FlowSlide_flow x y W h a cw t p = p + ∫ τ in (0 : ℝ)..t,
        (slideField x y W h a cw ∘ project) (FlowSlide_flow x y W h a cw τ p) := by
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (FlowSlide_bad_null (x := x) (y := y) (W := W) ha hh)
  by_contra hb
  apply hp
  refine FlowSlide_solves hW1 hh1 ha hh p ?_
  by_cases hbox : cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_box W h
  · left; by_contra hG; exact hb ⟨hbox, hG⟩
  · right; exact hbox

/-- The flow of the slide field is a regular Lagrangian flow (compression constant 2). -/
theorem FlowSlide_isFlow (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) :
    Superexponential.IsRegularLagrangianFlow (slideField x y W h a cw ∘ project)
      (FlowSlide_flow x y W h a cw) := by
  refine ⟨fun t _ => FlowSlide_measFlow ha hh t, fun p => (FlowSlide_contFlow ha hh p).continuousOn,
    FlowSlide_ae_solves hW1 hh1 ha hh, ?_⟩
  refine ⟨fun _ => univ, fun _ => 2, monotone_const, fun _ => MeasurableSet.univ,
    iUnion_const _, fun _ => by simp, ?_⟩
  intro _ t _
  rw [Measure.restrict_univ, Measure.le_iff]
  intro B hB
  rw [Measure.map_apply (FlowSlide_measFlow ha hh t) hB, Measure.smul_apply, smul_eq_mul]
  exact FlowSlide_flow_compress hW1 hh1 ha hh t hB

end

/-- Lemma A.1 for the slide: the conclusion of `lemma_A_1_statement` for `μ = Move.slide ...`. -/
theorem lemma_A_1_slide (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    ∃ v : TwoTorus → Plane, Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧
      Superexponential.DivergenceFree v ∧
      Superexponential.totalVariation v ≤ ENNReal.ofReal (16 * (Move.slide x y W h a cw).cost) ∧
      ∃ X : ℝ → Plane → Plane, Superexponential.IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ p, project (X 1 p) = (Move.slide x y W h a cw).map (project p) := by
  obtain ⟨m, b, d, tv⟩ := FlowSlide_static x y W h a cw hv
  obtain ⟨hW, hW1, ha, hah, hh1⟩ := hv
  have hh : 0 < h := ha.trans_le hah
  exact ⟨slideField x y W h a cw, m, b, d, tv, FlowSlide_flow x y W h a cw,
    FlowSlide_isFlow hW1 hh1 ha hh,
    Filter.Eventually.of_forall fun p => FlowSlide_flow_one hW1 hh1 p⟩

end TwoThirds
