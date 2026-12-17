import TwoThirds.AmbrosioSlideCoord

/-!
# The slide: derivatives of the action and of the time

Off the null set `AmbrosioSlide_N`, inside the rectangle, the point lies in one of four open regions
(the bottom and top trapezoids, the left and right triangles), on which the Hamiltonian
`H = a ψ` and the time `Ξ` on the level rectangle are affine in the centered coordinates
(`AmbrosioSlide_region`). If `u = σ J∇H` there, then `DΞ(u) = σ`: the time advances at rate `σ`.
Outside the closed rectangle `H` is locally `0` (`AmbrosioSlide_HY_out`).
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

open Superexponential (Plane project lattice)
open Superexponential.Ambrosio.Turn

/-- `H` as a function of the centered coordinates. -/
def AmbrosioSlide_HY (W h a : ℝ) (y : Plane) : ℝ :=
  a * max 0 (min (h / 2 - |y 1|) (h * (W / 2 - |y 0|) / a))

theorem AmbrosioSlide_H_eq (x y W h a : ℝ) (p : Plane) :
    AmbrosioSlide_H x y W h a p = AmbrosioSlide_HY W h a (AmbrosioSlide_Y x y W h p) := rfl

theorem AmbrosioSlide_affine (α c0 c1 : ℝ) (y : Plane) :
    HasFDerivAt (fun y' : Plane => α + (c0 * y' 0 + c1 * y' 1)) (c0 • coord 0 + c1 • coord 1) y := by
  refine (((c0 • coord 0 + c1 • coord 1 : Plane →L[ℝ] ℝ).hasFDerivAt (x := y)).const_add
    α).congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
  simp [coord_apply]

theorem AmbrosioSlide_affine_apply (c0 c1 : ℝ) (v : Plane) :
    (c0 • coord 0 + c1 • coord 1 : Plane →L[ℝ] ℝ) v = c0 * v 0 + c1 * v 1 := by
  simp [coord_apply]

/-- Off the jump lines, `Φ ∘ Y` has the derivative of `Φ` (`Y` is a translation there). -/
theorem AmbrosioSlide_hasFDerivAt_comp (x y W h : ℝ) {Φ : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    {p : Plane} (hk : ∀ i, AmbrosioSlide_Y x y W h p i ≠ -(1 / 2))
    (hΦ : HasFDerivAt Φ L (AmbrosioSlide_Y x y W h p)) :
    HasFDerivAt (fun q => Φ (AmbrosioSlide_Y x y W h q)) L p := by
  let τ : Plane → Plane := fun q => q - liftCenter (x + W / 2) (y + h / 2) 0 -
    lattice (nearest (p - liftCenter (x + W / 2) (y + h / 2) 0))
  have heq := ctr_eventuallyEq (x + W / 2) (y + h / 2) 0 hk
  have hcp : AmbrosioSlide_Y x y W h p = τ p := heq.self_of_nhds
  have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ Plane) p :=
    ((hasFDerivAt_id p).sub_const _).sub_const _
  rw [hcp] at hΦ
  have h1 := hΦ.comp p hτ
  rw [ContinuousLinearMap.comp_id] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [heq] with q hq
  show Φ (ctr (x + W / 2) (y + h / 2) 0 q) = Φ (τ q)
  rw [hq]

section
variable {W h a : ℝ}

theorem AmbrosioSlide_cont_coord (i : Fin 2) : Continuous fun y : Plane => y i :=
  (coord i).continuous

/-- Outside the closed rectangle `HY` is locally `0`. -/
theorem AmbrosioSlide_HY_out (ha : 0 < a) (hh : 0 < h) {y : Plane}
    (hout : W / 2 < |y 0| ∨ h / 2 < |y 1|) : HasFDerivAt (AmbrosioSlide_HY W h a) (0 : Plane →L[ℝ] ℝ) y := by
  have hm : Continuous fun y' : Plane => min (h / 2 - |y' 1|) (h * (W / 2 - |y' 0|) / a) :=
    (continuous_const.sub (AmbrosioSlide_cont_coord 1).abs).min
      ((continuous_const.mul (continuous_const.sub (AmbrosioSlide_cont_coord 0).abs)).div_const a)
  have h0 : min (h / 2 - |y 1|) (h * (W / 2 - |y 0|) / a) < 0 := by
    rcases hout with ho | ho
    · exact min_lt_of_right_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (by linarith)) ha)
    · exact min_lt_of_left_lt (by linarith)
  refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
  filter_upwards [hm.continuousAt.eventually_lt continuousAt_const h0] with y' hy'
  simp only [AmbrosioSlide_HY, max_eq_left hy'.le, mul_zero]

/-- **The four regions.** Inside the rectangle, off the axes and the corner segments, `HY` and the
time `XiY` are differentiable, and if `v = σ J∇H` then `DXiY(v) = σ`. -/
theorem AmbrosioSlide_region (ha : 0 < a) (hh : 0 < h) {y : Plane} (h0 : |y 0| < W / 2)
    (h1 : |y 1| < h / 2) (n0 : y 0 ≠ 0) (n1 : y 1 ≠ 0)
    (nT : (h / 2 - |y 1|) / h ≠ (W / 2 - |y 0|) / a) (σ : ℝ) :
    ∃ LH LX : Plane →L[ℝ] ℝ, HasFDerivAt (AmbrosioSlide_HY W h a) LH y ∧
      HasFDerivAt (AmbrosioSlide_XiY W h a) LX y ∧
      ∀ v : Plane, v 0 = -σ * LH (EuclideanSpace.single 1 1) →
        v 1 = σ * LH (EuclideanSpace.single 0 1) → LX v = σ := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  have c0 := AmbrosioSlide_cont_coord 0
  have c1 := AmbrosioSlide_cont_coord 1
  have gA : Continuous fun y' : Plane => (h / 2 - |y' 1|) / h :=
    (continuous_const.sub c1.abs).div_const h
  have gB : Continuous fun y' : Plane => (W / 2 - |y' 0|) / a :=
    (continuous_const.sub c0.abs).div_const a
  have e0 : ∀ᶠ y' in 𝓝 y, |y' 0| < W / 2 :=
    c0.abs.continuousAt.eventually_lt continuousAt_const h0
  have e1 : ∀ᶠ y' in 𝓝 y, |y' 1| < h / 2 :=
    c1.abs.continuousAt.eventually_lt continuousAt_const h1
  have s1 : ∀ c0' c1' : ℝ, (c0' • coord 0 + c1' • coord 1 : Plane →L[ℝ] ℝ)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane) = c1' := by
    intro c0' c1'; simp [coord_apply]
  have s0 : ∀ c0' c1' : ℝ, (c0' • coord 0 + c1' • coord 1 : Plane →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) = c0' := by
    intro c0' c1'; simp [coord_apply]
  rcases lt_or_gt_of_ne nT with hT | hT
  · have eT : ∀ᶠ y' in 𝓝 y, (h / 2 - |y' 1|) / h < (W / 2 - |y' 0|) / a :=
      gA.continuousAt.eventually_lt gB.continuousAt hT
    rcases lt_or_gt_of_ne n1 with hs | hs
    · -- the bottom trapezoid
      have es : ∀ᶠ y' in 𝓝 y, y' 1 < 0 := c1.continuousAt.eventually_lt continuousAt_const hs
      refine ⟨(0 : ℝ) • coord 0 +a • coord 1, (-1 / a) • coord 0 + (-1 / h) • coord 1, ?_, ?_, ?_⟩
      · refine (AmbrosioSlide_affine (a * (h / 2)) 0 a y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT, e1] with y' hs' hT' h1'
        rw [AmbrosioSlide_trap_iff ha hh] at hT'
        have hA : 0 ≤ h / 2 - |y' 1| := by linarith
        unfold AmbrosioSlide_HY; rw [min_eq_left hT'.le, max_eq_right hA, abs_of_neg hs']
        ring
      · refine (AmbrosioSlide_affine (W / a - 1 / 2 - W / 2 / a) (-1 / a) (-1 / h) y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT] with y' hs' hT'
        rw [AmbrosioSlide_XiY_bot ha hh hs' hT']
        field_simp; ring1
      · intro v hv0 hv1
        rw [s1] at hv0
        rw [s0] at hv1
        rw [AmbrosioSlide_affine_apply, hv0, hv1]
        field_simp; ring1
    · -- the top trapezoid
      have es : ∀ᶠ y' in 𝓝 y, 0 < y' 1 := continuousAt_const.eventually_lt c1.continuousAt hs
      refine ⟨(0 : ℝ) • coord 0 +(-a) • coord 1, (1 / a) • coord 0 + (5 / h) • coord 1, ?_, ?_, ?_⟩
      · refine (AmbrosioSlide_affine (a * (h / 2)) 0 (-a) y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT, e1] with y' hs' hT' h1'
        rw [AmbrosioSlide_trap_iff ha hh] at hT'
        have hA : 0 ≤ h / 2 - |y' 1| := by linarith
        unfold AmbrosioSlide_HY; rw [min_eq_left hT'.le, max_eq_right hA, abs_of_pos hs']
        ring
      · refine (AmbrosioSlide_affine (W / a + 1 - 5 / 2 + W / 2 / a) (1 / a) (5 / h) y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT] with y' hs' hT'
        rw [AmbrosioSlide_XiY_top ha hh hs' hT']
        field_simp; ring1
      · intro v hv0 hv1
        rw [s1] at hv0
        rw [s0] at hv1
        rw [AmbrosioSlide_affine_apply, hv0, hv1]
        field_simp; ring1
  · have eT : ∀ᶠ y' in 𝓝 y, (W / 2 - |y' 0|) / a < (h / 2 - |y' 1|) / h :=
      gB.continuousAt.eventually_lt gA.continuousAt hT
    rcases lt_or_gt_of_ne n0 with hs | hs
    · -- the left triangle
      have es : ∀ᶠ y' in 𝓝 y, y' 0 < 0 := c0.continuousAt.eventually_lt continuousAt_const hs
      refine ⟨h • coord 0 + (0 : ℝ) • coord 1,(-3 / a) • coord 0 + (1 / h) • coord 1, ?_, ?_, ?_⟩
      · refine (AmbrosioSlide_affine (h * (W / 2)) h 0 y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT, e0] with y' hs' hT' h0'
        rw [AmbrosioSlide_tri_iff ha hh] at hT'
        have hB : 0 ≤ h * (W / 2 - |y' 0|) / a :=
          div_nonneg (mul_nonneg hh.le (by linarith)) ha.le
        unfold AmbrosioSlide_HY; rw [min_eq_right hT'.le, max_eq_right hB, abs_of_neg hs']
        field_simp; ring1
      · refine (AmbrosioSlide_affine (W / a - 3 * (W / 2) / a + 1 / 2) (-3 / a) (1 / h) y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT] with y' hs' hT'
        rw [AmbrosioSlide_XiY_left ha hh hs' hT']
        field_simp; ring1
      · intro v hv0 hv1
        rw [s1] at hv0
        rw [s0] at hv1
        rw [AmbrosioSlide_affine_apply, hv0, hv1]
        field_simp; ring1
    · -- the right triangle
      have es : ∀ᶠ y' in 𝓝 y, 0 < y' 0 := continuousAt_const.eventually_lt c0.continuousAt hs
      refine ⟨(-h) • coord 0 + (0 : ℝ) • coord 1,(7 / a) • coord 0 + (-1 / h) • coord 1, ?_, ?_, ?_⟩
      · refine (AmbrosioSlide_affine (h * (W / 2)) (-h) 0 y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT, e0] with y' hs' hT' h0'
        rw [AmbrosioSlide_tri_iff ha hh] at hT'
        have hB : 0 ≤ h * (W / 2 - |y' 0|) / a :=
          div_nonneg (mul_nonneg hh.le (by linarith)) ha.le
        unfold AmbrosioSlide_HY; rw [min_eq_right hT'.le, max_eq_right hB, abs_of_pos hs']
        field_simp; ring1
      · refine (AmbrosioSlide_affine (2 * (W / a) + 2 - 7 * (W / 2) / a - 1 / 2) (7 / a) (-1 / h)
          y).congr_of_eventuallyEq ?_
        filter_upwards [es, eT] with y' hs' hT'
        rw [AmbrosioSlide_XiY_right ha hh hs' hT']
        field_simp; ring1
      · intro v hv0 hv1
        rw [s1] at hv0
        rw [s0] at hv1
        rw [AmbrosioSlide_affine_apply, hv0, hv1]
        field_simp; ring1

end

end TwoThirds
