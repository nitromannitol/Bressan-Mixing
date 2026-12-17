import TwoThirds.HalfFlow
import TwoThirds.HalfFieldTV

/-!
# The flow of the half turn field solves the equation of the field

`halfFlow_solves`: for every start `x` and `t ∈ [0, 1]`, `X(t) = x + ∫₀ᵗ v(X(τ)) dτ` with
`v = halfField ∘ project`, as `Superexponential.TurnFlow.solves_all` for the turn: inside the
rectangle the centered flow is `(w U₁, h U₂)` with `U(t) = ρ • squarePath(θ + 4t)`, whose
derivative off the countably many times when `θ + 4t` is an odd integer (a corner) is
`(w V₁(U), h V₂(U))`, the field (`HalfFlow_hField_sc`).

`halfFlow_regular`: the flow is a regular Lagrangian flow, given the compression bound
`HalfFlowCompression` (the analogue of `Superexponential.TurnFlowCompression`, to be proved as in
`TurnFlowRegular`, `TurnFlowPlane`). `lemma_A_1_half_of_compression`: Lemma A.1 for the half turn,
given the same bound.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project centered measurable_centered measurable_project
  squarePath supNorm squareAngle DivergenceFree totalVariation IsRegularLagrangianFlow)
open Superexponential.TurnFlow

/-- The linear map `p ↦ (w p₁, h p₂)` into the plane. -/
def HalfFlow_L (w h : ℝ) : ℝ × ℝ →L[ℝ] Plane :=
  toPlaneL.comp (LinearMap.toContinuousLinearMap (lin2 w 0 0 h))

theorem HalfFlow_L_apply (w h : ℝ) (p : ℝ × ℝ) : HalfFlow_L w h p = toPlane (w * p.1, h * p.2) := by
  show toPlane (lin2 w 0 0 h p) = _
  rw [lin2_apply]; simp

/-- The field at `(w p₁, h p₂)` inside the rectangle is `(w V₁(p), h V₂(p))`. -/
theorem HalfFlow_hField_sc {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : ℝ × ℝ}
    (hp : supNorm p < 1 / 2) :
    hField w h (w * p.1, h * p.2) = HalfFlow_L w h (HalfFlow_V p) := by
  rw [HalfFlow_L_apply]
  unfold hField HalfFlow_V
  have e1 : |w * p.1| / w = |p.1| := by rw [abs_mul, abs_of_pos hw, mul_div_cancel_left₀ _ hw.ne']
  have e2 : |h * p.2| / h = |p.2| := by rw [abs_mul, abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']
  have e3 : w * p.1 / w = p.1 := mul_div_cancel_left₀ _ hw.ne'
  have e4 : h * p.2 / h = p.2 := mul_div_cancel_left₀ _ hh.ne'
  simp only [e1, e2, e3, e4]
  rw [if_pos (show max |p.1| |p.2| < 1 / 2 from hp)]
  split_ifs <;> ext i <;> fin_cases i <;> simp [toPlane] <;> ring

/-- The field outside the rectangle vanishes. -/
theorem HalfFlow_hField_out {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {y : ℝ × ℝ}
    (hlt : ¬ supNorm (HalfFlow_un w h y) < 1 / 2) : hField w h y = 0 := by
  unfold hField
  rw [if_neg]
  intro h'
  apply hlt
  show max |y.1 / w| |y.2 / h| < 1 / 2
  rwa [abs_div, abs_div, abs_of_pos hw, abs_of_pos hh]

theorem HalfFlow_flow_eq_of_lt {x₀ y₀ w h : ℝ} {x : Plane}
    (hlt : supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) < 1 / 2) (τ : ℝ) :
    halfFlow x₀ y₀ w h τ x = x + (HalfFlow_L w h
      (HalfFlow_U (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) τ) -
        toPlane (HalfFlow_cen x₀ y₀ w h x)) := by
  unfold halfFlow
  rw [HalfFlow_of_lt hlt, HalfFlow_toPlane_sub, HalfFlow_L_apply]

theorem HalfFlow_zero {x₀ y₀ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (x : Plane) :
    halfFlow x₀ y₀ w h 0 x = x := by
  unfold halfFlow
  rw [HalfFlow_centered_zero hw hh, sub_self, HalfFlow_toPlane_zero, add_zero]

/-- Away from countably many times, the flow solves the equation of the field. -/
theorem HalfFlow_hasDerivAt {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (x : Plane) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hk : ∀ k : ℤ, rectAngle w h (HalfFlow_cen x₀ y₀ w h x) + 4 * τ ≠ 2 * k + 1) :
    HasDerivAt (fun t => halfFlow x₀ y₀ w h t x)
      (halfField x₀ y₀ w h (project (halfFlow x₀ y₀ w h τ x))) τ := by
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  rw [HalfFlow_field_along hw hw1 hh hh1 hτ' x]
  by_cases hlt : supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) < 1 / 2
  · have ef : (fun t => halfFlow x₀ y₀ w h t x) = fun t => x + (HalfFlow_L w h
        (HalfFlow_U (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) t) -
          toPlane (HalfFlow_cen x₀ y₀ w h x)) := funext (HalfFlow_flow_eq_of_lt hlt)
    rw [ef, HalfFlow_of_lt hlt, HalfFlow_hField_sc hw hh (by rw [HalfFlow_U_supNorm _ hτ']; exact hlt)]
    exact (((HalfFlow_L w h).hasFDerivAt.comp_hasDerivAt τ
      (HalfFlow_U_hasDerivAt _ hτ hk)).sub_const _).const_add x
  · have ef : (fun t => halfFlow x₀ y₀ w h t x) = fun _ => x := funext fun t => by
      unfold halfFlow; rw [HalfFlow_of_not_lt hlt, sub_self, HalfFlow_toPlane_zero, add_zero]
    rw [ef, HalfFlow_of_not_lt hlt, HalfFlow_hField_out hw hh hlt]
    exact hasDerivAt_const τ x

theorem HalfFlow_countable (a : ℝ) : {τ : ℝ | ∃ k : ℤ, a + 4 * τ = 2 * k + 1}.Countable := by
  refine (Set.countable_range (fun k : ℤ => ((2 * k + 1 : ℝ) - a) / 4)).mono ?_
  rintro τ ⟨k, hk⟩
  refine ⟨k, ?_⟩
  show ((2 * (k : ℝ) + 1) - a) / 4 = τ
  linarith

theorem measurable_halfFlow (x₀ y₀ w h t : ℝ) : Measurable (halfFlow x₀ y₀ w h t) := by
  have hc : Measurable (HalfFlow_cen x₀ y₀ w h) := (measurable_centered _).comp measurable_project
  show Measurable fun x => x + toPlane (halfCenteredFlow w h t (HalfFlow_cen x₀ y₀ w h x) -
    HalfFlow_cen x₀ y₀ w h x)
  exact measurable_id.add (continuous_toPlane.measurable.comp
    (((HalfFlow_measurable_centered w h t).comp hc).sub hc))

theorem continuous_halfFlow_time (x₀ y₀ w h : ℝ) (x : Plane) :
    Continuous fun t => halfFlow x₀ y₀ w h t x := by
  show Continuous fun t => x + toPlane (halfCenteredFlow w h t (HalfFlow_cen x₀ y₀ w h x) -
    HalfFlow_cen x₀ y₀ w h x)
  exact continuous_const.add (continuous_toPlane.comp
    ((HalfFlow_continuous_centered w h _).sub continuous_const))

/-- The integral equation along every trajectory. -/
theorem halfFlow_solves {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (x : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (halfField x₀ y₀ w h ∘ project) (halfFlow x₀ y₀ w h τ x))
        volume 0 t ∧
      halfFlow x₀ y₀ w h t x = x + ∫ τ in (0 : ℝ)..t,
        (halfField x₀ y₀ w h ∘ project) (halfFlow x₀ y₀ w h τ x) := by
  intro t ht
  have hcont := continuous_halfFlow_time x₀ y₀ w h x
  set g : ℝ → Plane := fun τ => (halfField x₀ y₀ w h ∘ project) (halfFlow x₀ y₀ w h τ x) with hg
  have hint : IntervalIntegrable g volume 0 t := by
    refine (intervalIntegrable_const (c := 2 * max w h)).mono_fun' ?_ ?_
    · exact (((halfField_measurable x₀ y₀ w h).comp measurable_project).comp
        hcont.measurable).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun τ => halfField_bounded x₀ y₀ w h hw hh _
  refine ⟨hint, ?_⟩
  have hd : ∀ τ ∈ Ioo 0 t \ {τ | ∃ k : ℤ, rectAngle w h (HalfFlow_cen x₀ y₀ w h x) + 4 * τ =
      2 * k + 1}, HasDerivAt (fun s => halfFlow x₀ y₀ w h s x) (g τ) τ := by
    rintro τ ⟨hτ, hτE⟩
    exact HalfFlow_hasDerivAt hw hw1 hh hh1 x ⟨hτ.1, hτ.2.trans_le ht.2⟩ (fun k hk => hτE ⟨k, hk⟩)
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun s => halfFlow x₀ y₀ w h s x) g ht.1 (HalfFlow_countable _) hcont.continuousOn hd hint
  rw [this]
  simp only [HalfFlow_zero hw hh]
  abel

/-- The compression of Lebesgue measure by the flow of the half turn field (to be proved as
`Superexponential.TurnFlowCompression`). -/
def HalfFlowCompression : Prop :=
  ∀ (x₀ y₀ w h : ℝ), 0 < w → w ≤ 1 → 0 < h → h ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set Plane,
    MeasurableSet B → volume (halfFlow x₀ y₀ w h t ⁻¹' B) ≤ 16 * volume B

/-- Given the compression bound, the flow is a regular Lagrangian flow of the half turn field. -/
theorem halfFlow_regular (H : HalfFlowCompression) {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    IsRegularLagrangianFlow (halfField x₀ y₀ w h ∘ project) (halfFlow x₀ y₀ w h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun t _ => measurable_halfFlow x₀ y₀ w h t
  · exact fun x => (continuous_halfFlow_time x₀ y₀ w h x).continuousOn
  · exact Filter.Eventually.of_forall fun x => halfFlow_solves hw hw1 hh hh1 x
  · refine ⟨fun _ => univ, fun _ => 16, monotone_const, fun _ => MeasurableSet.univ,
      iUnion_const _, fun _ => by simp, ?_⟩
    intro _ t ht
    rw [Measure.restrict_univ, Measure.le_iff]
    intro B hB
    rw [Measure.map_apply (measurable_halfFlow x₀ y₀ w h t) hB, Measure.smul_apply, smul_eq_mul]
    exact H x₀ y₀ w h hw hw1 hh hh1 t ht B hB

/-- Lemma A.1 for the half turn, given the compression bound. -/
theorem lemma_A_1_half_of_compression (H : HalfFlowCompression) (x₀ y₀ w h : ℝ)
    (hv : (Move.half x₀ y₀ w h).Valid) :
    ∃ v : TwoTorus → Plane, Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ DivergenceFree v ∧
      totalVariation v ≤ ENNReal.ofReal (16 * (Move.half x₀ y₀ w h).cost) ∧
      ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ p, project (X 1 p) = (Move.half x₀ y₀ w h).map (project p) := by
  obtain ⟨hw, hw1, hh, hh1⟩ := hv
  exact ⟨halfField x₀ y₀ w h, halfField_measurable x₀ y₀ w h,
    ⟨_, halfField_bounded x₀ y₀ w h hw hh⟩, halfField_divFree x₀ y₀ w h hw hw1 hh hh1,
    halfField_tv x₀ y₀ w h hw hw1 hh hh1, halfFlow x₀ y₀ w h, halfFlow_regular H hw hw1 hh hh1,
    Filter.Eventually.of_forall fun p => halfFlow_one hw hw1 hh hh1 p⟩

end TwoThirds
