import TwoThirds.HalfField
import TwoThirds.Statements
import Superexponential.TurnFlow

/-!
# The flow of the half turn field (tex 443)

In the centered coordinates `y` of `rect x₀ y₀ w h` and the scaled coordinates
`s = (y₁/w, y₂/h)` (`HalfFlow_un`), the field `hField w h` is `(w V₁(s), h V₂(s))` with
`V(s) = (0, 4 s₁)` where `|s₂| < |s₁|` and `(-4 s₂, 0)` otherwise (`HalfFlow_V`): twice the field
of the square turn of `Superexponential.TurnFlowDefs` at `ℓ = 1`. A point with
`ρ = supNorm s < 1/2` moves along the level rectangle `ρ • rectPath w h`, the rectangle analogue of
`squarePath`: its angle moves at rate `4`, so each side (an angle interval of length `2`) takes
time `1/2`, at speed `4hρ` on the vertical sides and `4wρ` on the horizontal ones; at time one the
angle has moved by `4`, half of the perimeter, and the point is at `-y` (`HalfFlow_centered_one`).

The angle `rectAngle` is `squareAngle s ∈ (-1, 7]` moved into `(-3, 5]` (`HalfFlow_angle`), so that
the angles `rectAngle + 4t`, `t ∈ [0, 1]`, stay in `(-3, 9]`, where the formulas of
`Superexponential.TurnFlowPath` hold.

`halfFlow_one`: at time one the flow is the half turn `(Move.half x₀ y₀ w h).map` (for every
start). `halfFlow_solves`: the integral equation `X(t) = x + ∫₀ᵗ v(X)` for every start.
`measurable_halfFlow`, `continuous_halfFlow_time`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project centered measurable_centered measurable_project
  squarePath supNorm squareAngle)
open Superexponential.TurnFlow

/-! ### The path and the angle -/

/-- The scaled coordinates `(y₁/w, y₂/h)`. -/
def HalfFlow_un (w h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1 / w, y.2 / h)

/-- The angle of `s` on the boundary of `[-1, 1]²`, in `(-3, 5]`. -/
def HalfFlow_angle (s : ℝ × ℝ) : ℝ :=
  if 5 < squareAngle s then squareAngle s - 8 else squareAngle s

/-- The arclength parametrization of the boundary of `[-1, 1]²` scaled to `[-w, w] × [-h, h]`. -/
def rectPath (w h θ : ℝ) : ℝ × ℝ := (w * (squarePath θ).1, h * (squarePath θ).2)

/-- The angle of `y` on its level rectangle. -/
def rectAngle (w h : ℝ) (y : ℝ × ℝ) : ℝ := HalfFlow_angle (HalfFlow_un w h y)

/-- The flow of the half turn field in centered coordinates. -/
def halfCenteredFlow (w h t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  if supNorm (HalfFlow_un w h y) < 1 / 2 then
    supNorm (HalfFlow_un w h y) • rectPath w h (rectAngle w h y + 4 * t)
  else y

/-- The centered coordinates of `x` with respect to the center of `rect x₀ y₀ w h`. -/
def HalfFlow_cen (x₀ y₀ w h : ℝ) (x : Plane) : ℝ × ℝ := centered (halfCenter x₀ y₀ w h) (project x)

/-- The flow of the half turn field on the plane. -/
def halfFlow (x₀ y₀ w h t : ℝ) (x : Plane) : Plane :=
  x + toPlane (halfCenteredFlow w h t (HalfFlow_cen x₀ y₀ w h x) - HalfFlow_cen x₀ y₀ w h x)

/-- The motion in the scaled coordinates. -/
def HalfFlow_U (s : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := supNorm s • squarePath (HalfFlow_angle s + 4 * t)

/-- The field in the scaled coordinates, inside the square. -/
def HalfFlow_V (p : ℝ × ℝ) : ℝ × ℝ := if |p.2| < |p.1| then (0, 4 * p.1) else (-(4 * p.2), 0)

theorem HalfFlow_angle_spec {s : ℝ × ℝ} (hs : s ≠ 0) :
    HalfFlow_angle s ∈ Ioc (-3 : ℝ) 5 ∧ supNorm s • squarePath (HalfFlow_angle s) = s := by
  obtain ⟨⟨a1, a2⟩, e⟩ := squareAngle_spec hs
  unfold HalfFlow_angle
  split_ifs with h5
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [squarePath_Icc_m3_m1 ⟨by linarith, by linarith⟩]
    rw [squarePath_Icc_5_7 ⟨h5.le, a2⟩] at e
    rw [show squareAngle s - 8 + 2 = squareAngle s - 6 by ring]
    exact e
  · exact ⟨⟨by linarith, not_lt.mp h5⟩, e⟩

theorem HalfFlow_squarePath_add_four {b : ℝ} (hb : b ∈ Icc (-3 : ℝ) 5) :
    squarePath (b + 4) = -squarePath b := by
  have h1 := squarePath_add_two (w := b) ⟨hb.1, by linarith [hb.2]⟩
  have h2 := squarePath_add_two (w := b + 2) ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [show b + 4 = b + 2 + 2 by ring, h2, h1]
  ext <;> simp

theorem HalfFlow_U_zero (s : ℝ × ℝ) : HalfFlow_U s 0 = s := by
  by_cases hs : s = 0
  · subst hs; simp [HalfFlow_U, supNorm]
  · unfold HalfFlow_U; rw [mul_zero, add_zero]; exact (HalfFlow_angle_spec hs).2

theorem HalfFlow_U_one (s : ℝ × ℝ) : HalfFlow_U s 1 = -s := by
  by_cases hs : s = 0
  · subst hs; simp [HalfFlow_U, supNorm]
  · obtain ⟨⟨a1, a2⟩, e⟩ := HalfFlow_angle_spec hs
    unfold HalfFlow_U
    rw [mul_one, HalfFlow_squarePath_add_four ⟨a1.le, a2⟩, smul_neg, e]

theorem HalfFlow_U_supNorm (s : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    supNorm (HalfFlow_U s t) = supNorm s := by
  by_cases hs : s = 0
  · subst hs; simp [HalfFlow_U, supNorm]
  · obtain ⟨⟨a1, a2⟩, _⟩ := HalfFlow_angle_spec hs
    unfold HalfFlow_U
    rw [supNorm_smul, supNorm_squarePath ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one,
      abs_of_nonneg (supNorm_nonneg s)]

/-- Away from the corners, the motion has velocity `V`. -/
theorem HalfFlow_U_hasDerivAt (s : ℝ × ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hk : ∀ k : ℤ, HalfFlow_angle s + 4 * τ ≠ 2 * k + 1) :
    HasDerivAt (HalfFlow_U s) (HalfFlow_V (HalfFlow_U s τ)) τ := by
  by_cases hs : s = 0
  · subst hs
    have e : HalfFlow_U 0 = fun _ => 0 := funext fun t => by simp [HalfFlow_U, supNorm]
    have e0 : HalfFlow_V 0 = 0 := by unfold HalfFlow_V; ext <;> simp
    simp only [e, e0]
    exact hasDerivAt_const τ 0
  · obtain ⟨⟨a1, a2⟩, _⟩ := HalfFlow_angle_spec hs
    have hr : 0 < supNorm s := supNorm_pos hs
    have hw' : HalfFlow_angle s + 4 * τ ∈ Ioo (-3 : ℝ) 9 :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hlin : HasDerivAt (fun t : ℝ => HalfFlow_angle s + 4 * t) 4 τ := by
      simpa using ((hasDerivAt_id τ).const_mul 4).const_add (HalfFlow_angle s)
    have hd2 : HasDerivAt (HalfFlow_U s) (supNorm s •
        ((4 : ℝ) • tangent (squarePath (HalfFlow_angle s + 4 * τ)))) τ :=
      ((hasDerivAt_squarePath hw' hk).scomp τ hlin).const_smul (supNorm s)
    convert hd2 using 1
    set q := squarePath (HalfFlow_angle s + 4 * τ)
    show HalfFlow_V (supNorm s • q) = supNorm s • (4 : ℝ) • tangent q
    have key : |(supNorm s • q).2| < |(supNorm s • q).1| ↔ |q.2| < |q.1| := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr]
      exact mul_lt_mul_iff_right₀ hr
    unfold HalfFlow_V tangent
    by_cases hq : |q.2| < |q.1|
    · rw [if_pos (key.mpr hq), if_pos hq]; ext <;> simp <;> ring
    · rw [if_neg (fun h' => hq (key.mp h')), if_neg hq]; ext <;> simp <;> ring

/-! ### The centered flow -/

theorem HalfFlow_of_lt {w h t : ℝ} {y : ℝ × ℝ} (hlt : supNorm (HalfFlow_un w h y) < 1 / 2) :
    halfCenteredFlow w h t y =
      (w * (HalfFlow_U (HalfFlow_un w h y) t).1, h * (HalfFlow_U (HalfFlow_un w h y) t).2) := by
  unfold halfCenteredFlow
  rw [if_pos hlt]
  unfold rectPath rectAngle HalfFlow_U
  ext <;> simp <;> ring

theorem HalfFlow_of_not_lt {w h t : ℝ} {y : ℝ × ℝ} (hlt : ¬ supNorm (HalfFlow_un w h y) < 1 / 2) :
    halfCenteredFlow w h t y = y := by
  unfold halfCenteredFlow; rw [if_neg hlt]

theorem HalfFlow_centered_zero {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (y : ℝ × ℝ) :
    halfCenteredFlow w h 0 y = y := by
  by_cases hlt : supNorm (HalfFlow_un w h y) < 1 / 2
  · rw [HalfFlow_of_lt hlt, HalfFlow_U_zero]
    have := hw.ne'
    have := hh.ne'
    unfold HalfFlow_un
    refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
  · exact HalfFlow_of_not_lt hlt

/-- At time one the centered flow is `y ↦ -y` on the rectangle. -/
theorem HalfFlow_centered_one {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {y : ℝ × ℝ}
    (hlt : supNorm (HalfFlow_un w h y) < 1 / 2) : halfCenteredFlow w h 1 y = -y := by
  rw [HalfFlow_of_lt hlt, HalfFlow_U_one]
  have := hw.ne'
  have := hh.ne'
  unfold HalfFlow_un
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> field_simp

theorem HalfFlow_mem_cell {w h t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ} (hy : InCell y) : InCell (halfCenteredFlow w h t y) := by
  by_cases hlt : supNorm (HalfFlow_un w h y) < 1 / 2
  · rw [HalfFlow_of_lt hlt]
    set p := HalfFlow_U (HalfFlow_un w h y) t
    have hs : supNorm p = supNorm (HalfFlow_un w h y) := HalfFlow_U_supNorm _ ht
    have b1 := abs_fst_le_supNorm p
    have b2 := abs_snd_le_supNorm p
    rw [hs] at b1 b2
    have c1 : |w * p.1| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hw]
      have := mul_le_of_le_one_left (abs_nonneg p.1) hw1
      linarith
    have c2 : |h * p.2| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hh]
      have := mul_le_of_le_one_left (abs_nonneg p.2) hh1
      linarith
    have d1 := abs_lt.mp c1
    have d2 := abs_lt.mp c2
    exact ⟨⟨by linarith [d1.1], d1.2⟩, ⟨by linarith [d2.1], d2.2⟩⟩
  · rw [HalfFlow_of_not_lt hlt]; exact hy

theorem HalfFlow_continuous_centered (w h : ℝ) (y : ℝ × ℝ) :
    Continuous fun t => halfCenteredFlow w h t y := by
  by_cases hlt : supNorm (HalfFlow_un w h y) < 1 / 2
  · simp only [halfCenteredFlow, if_pos hlt, rectPath]
    have hp : Continuous fun t : ℝ => squarePath (rectAngle w h y + 4 * t) :=
      continuous_squarePath.comp (continuous_const.add (continuous_const.mul continuous_id))
    exact ((hp.fst.const_mul w).prodMk (hp.snd.const_mul h)).const_smul
      (supNorm (HalfFlow_un w h y))
  · simp only [halfCenteredFlow, if_neg hlt]
    exact continuous_const

theorem HalfFlow_measurable_un (w h : ℝ) : Measurable (HalfFlow_un w h) :=
  (measurable_fst.div_const w).prodMk (measurable_snd.div_const h)

theorem HalfFlow_measurable_angle : Measurable HalfFlow_angle := by
  unfold HalfFlow_angle
  exact Measurable.ite (measurableSet_lt measurable_const measurable_squareAngle)
    (measurable_squareAngle.sub_const 8) measurable_squareAngle

theorem HalfFlow_measurable_centered (w h t : ℝ) : Measurable (halfCenteredFlow w h t) := by
  have hn := measurable_supNorm.comp (HalfFlow_measurable_un w h)
  unfold halfCenteredFlow
  refine Measurable.ite (measurableSet_lt hn measurable_const) ?_ measurable_id
  refine hn.smul ?_
  unfold rectPath rectAngle
  have hp := continuous_squarePath.measurable.comp
    ((HalfFlow_measurable_angle.comp (HalfFlow_measurable_un w h)).add_const (4 * t))
  exact (hp.fst.const_mul w).prodMk (hp.snd.const_mul h)

/-! ### Centered coordinates on the plane -/

theorem HalfFlow_toPlane_sub (a b : ℝ × ℝ) : toPlane (a - b) = toPlane a - toPlane b :=
  toPlaneL.map_sub a b

theorem HalfFlow_toPlane_zero : toPlane (0 : ℝ × ℝ) = 0 := by
  ext i; fin_cases i <;> simp [toPlane]

theorem HalfFlow_cen_eq (x₀ y₀ w h : ℝ) (x : Plane) :
    HalfFlow_cen x₀ y₀ w h x =
      (wrapCentered (x 0 - (x₀ + w / 2)), wrapCentered (x 1 - (y₀ + h / 2))) :=
  centered_project (x₀ + w / 2, y₀ + h / 2) x

theorem HalfFlow_inCell (x₀ y₀ w h : ℝ) (x : Plane) : InCell (HalfFlow_cen x₀ y₀ w h x) := by
  rw [HalfFlow_cen_eq]; exact ⟨wrapCentered_mem _, wrapCentered_mem _⟩

theorem HalfFlow_wrap_add (u d : ℝ) (h : wrapCentered u + d ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    wrapCentered (u + d) = wrapCentered u + d := by
  have e : u + d = (d + wrapCentered u) + (⌊u + 1 / 2⌋ : ℤ) := by unfold wrapCentered; ring
  rw [e, wrapCentered_add_int, wrapCentered_of_mem (by rw [add_comm]; exact h), add_comm]

theorem HalfFlow_cen_add (x₀ y₀ w h : ℝ) (x : Plane) (d : ℝ × ℝ)
    (h1 : (HalfFlow_cen x₀ y₀ w h x).1 + d.1 ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (h2 : (HalfFlow_cen x₀ y₀ w h x).2 + d.2 ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    HalfFlow_cen x₀ y₀ w h (x + toPlane d) = HalfFlow_cen x₀ y₀ w h x + d := by
  have e0 := HalfFlow_cen_eq x₀ y₀ w h x
  have e1 := HalfFlow_cen_eq x₀ y₀ w h (x + toPlane d)
  rw [e0] at h1 h2
  rw [e0, e1]
  simp only [PiLp.add_apply, toPlane_apply_zero, toPlane_apply_one]
  refine Prod.ext ?_ ?_
  · show wrapCentered (x 0 + d.1 - (x₀ + w / 2)) = wrapCentered (x 0 - (x₀ + w / 2)) + d.1
    rw [show x 0 + d.1 - (x₀ + w / 2) = x 0 - (x₀ + w / 2) + d.1 by ring]
    exact HalfFlow_wrap_add _ _ h1
  · show wrapCentered (x 1 + d.2 - (y₀ + h / 2)) = wrapCentered (x 1 - (y₀ + h / 2)) + d.2
    rw [show x 1 + d.2 - (y₀ + h / 2) = x 1 - (y₀ + h / 2) + d.2 by ring]
    exact HalfFlow_wrap_add _ _ h2

theorem HalfFlow_cen_flow {x₀ y₀ w h t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    HalfFlow_cen x₀ y₀ w h (halfFlow x₀ y₀ w h t x) =
      halfCenteredFlow w h t (HalfFlow_cen x₀ y₀ w h x) := by
  have hc := HalfFlow_mem_cell hw hw1 hh hh1 ht (HalfFlow_inCell x₀ y₀ w h x)
  set y := HalfFlow_cen x₀ y₀ w h x
  set Y := halfCenteredFlow w h t y
  have f1 : y.1 + (Y - y).1 = Y.1 := by simp
  have f2 : y.2 + (Y - y).2 = Y.2 := by simp
  show HalfFlow_cen x₀ y₀ w h (x + toPlane (Y - y)) = Y
  rw [HalfFlow_cen_add x₀ y₀ w h x (Y - y) (by rw [f1]; exact hc.1) (by rw [f2]; exact hc.2)]
  abel

/-- The field along the flow, in centered coordinates. -/
theorem HalfFlow_field_along {x₀ y₀ w h t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    halfField x₀ y₀ w h (project (halfFlow x₀ y₀ w h t x)) =
      hField w h (halfCenteredFlow w h t (HalfFlow_cen x₀ y₀ w h x)) := by
  unfold halfField
  exact congrArg (hField w h) (HalfFlow_cen_flow hw hw1 hh hh1 ht x)

/-! ### The time-one map -/

theorem HalfFlow_coe_fst (x₀ y₀ w h : ℝ) (x : Plane) :
    (((HalfFlow_cen x₀ y₀ w h x).1 : ℝ) : UnitAddCircle) =
      ((x 0 : ℝ) : UnitAddCircle) - ((x₀ + w / 2 : ℝ) : UnitAddCircle) := by
  rw [HalfFlow_cen_eq]; dsimp only; rw [coe_wrapCentered, AddCircle.coe_sub]

theorem HalfFlow_coe_snd (x₀ y₀ w h : ℝ) (x : Plane) :
    (((HalfFlow_cen x₀ y₀ w h x).2 : ℝ) : UnitAddCircle) =
      ((x 1 : ℝ) : UnitAddCircle) - ((y₀ + h / 2 : ℝ) : UnitAddCircle) := by
  rw [HalfFlow_cen_eq]; dsimp only; rw [coe_wrapCentered, AddCircle.coe_sub]

theorem HalfFlow_mem_rect_iff {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (x : Plane) :
    project x ∈ rect x₀ y₀ w h ↔ supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) < 1 / 2 := by
  rw [HalfFlow_cen_eq]
  unfold supNorm HalfFlow_un
  dsimp only
  rw [max_lt_iff, abs_div, abs_div, abs_of_pos hw, abs_of_pos hh, div_lt_iff₀ hw,
    div_lt_iff₀ hh, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have e1 : ((p : ℝ) : UnitAddCircle) = ((x 0 : ℝ) : UnitAddCircle) := congrArg Prod.fst he
    have e2 : ((q : ℝ) : UnitAddCircle) = ((x 1 : ℝ) : UnitAddCircle) := congrArg Prod.snd he
    have f1 : wrapCentered (x 0 - (x₀ + w / 2)) = p - (x₀ + w / 2) := by
      rw [← wrapCentered_congr (a := p - (x₀ + w / 2)) (b := x 0 - (x₀ + w / 2)) (by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, e1])]
      exact wrapCentered_of_mem ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
    have f2 : wrapCentered (x 1 - (y₀ + h / 2)) = q - (y₀ + h / 2) := by
      rw [← wrapCentered_congr (a := q - (y₀ + h / 2)) (b := x 1 - (y₀ + h / 2)) (by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, e2])]
      exact wrapCentered_of_mem ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩
    rw [f1, f2]
    exact ⟨⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩,
      ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    refine ⟨(x₀ + w / 2 + wrapCentered (x 0 - (x₀ + w / 2)),
      y₀ + h / 2 + wrapCentered (x 1 - (y₀ + h / 2))),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    show ((((x₀ + w / 2 + wrapCentered (x 0 - (x₀ + w / 2)) : ℝ)) : UnitAddCircle),
      (((y₀ + h / 2 + wrapCentered (x 1 - (y₀ + h / 2)) : ℝ)) : UnitAddCircle)) =
      (((x 0 : ℝ) : UnitAddCircle), ((x 1 : ℝ) : UnitAddCircle))
    have k : ∀ c u : ℝ, ((c + wrapCentered (u - c) : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
      fun c u => by rw [AddCircle.coe_add, coe_wrapCentered, AddCircle.coe_sub]; abel
    rw [k, k]

/-- At time one the flow of the half turn field is the half turn. -/
theorem halfFlow_one {x₀ y₀ w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (x : Plane) :
    project (halfFlow x₀ y₀ w h 1 x) = (Move.half x₀ y₀ w h).map (project x) := by
  by_cases hm : project x ∈ rect x₀ y₀ w h
  · have hs := (HalfFlow_mem_rect_iff hw hw1 hh hh1 x).mp hm
    simp only [TwoThirds.Move.map, if_pos hm]
    rw [halfFlow, HalfFlow_centered_one hw hh hs, project_add_toPlane]
    have c1 := HalfFlow_coe_fst x₀ y₀ w h x
    have c2 := HalfFlow_coe_snd x₀ y₀ w h x
    have p1 : ((2 * x₀ + w : ℝ) : UnitAddCircle) =
        ((x₀ + w / 2 : ℝ) : UnitAddCircle) + ((x₀ + w / 2 : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add, show x₀ + w / 2 + (x₀ + w / 2) = 2 * x₀ + w by ring]
    have p2 : ((2 * y₀ + h : ℝ) : UnitAddCircle) =
        ((y₀ + h / 2 : ℝ) : UnitAddCircle) + ((y₀ + h / 2 : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add, show y₀ + h / 2 + (y₀ + h / 2) = 2 * y₀ + h by ring]
    refine Prod.ext ?_ ?_
    · show ((x 0 : ℝ) : UnitAddCircle) +
          (((-HalfFlow_cen x₀ y₀ w h x - HalfFlow_cen x₀ y₀ w h x).1 : ℝ) : UnitAddCircle) =
        ((2 * x₀ + w : ℝ) : UnitAddCircle) - ((x 0 : ℝ) : UnitAddCircle)
      rw [Prod.fst_sub, Prod.fst_neg, AddCircle.coe_sub, AddCircle.coe_neg, c1, p1]
      abel
    · show ((x 1 : ℝ) : UnitAddCircle) +
          (((-HalfFlow_cen x₀ y₀ w h x - HalfFlow_cen x₀ y₀ w h x).2 : ℝ) : UnitAddCircle) =
        ((2 * y₀ + h : ℝ) : UnitAddCircle) - ((x 1 : ℝ) : UnitAddCircle)
      rw [Prod.snd_sub, Prod.snd_neg, AddCircle.coe_sub, AddCircle.coe_neg, c2, p2]
      abel
  · have hs : ¬ supNorm (HalfFlow_un w h (HalfFlow_cen x₀ y₀ w h x)) < 1 / 2 :=
      fun h' => hm ((HalfFlow_mem_rect_iff hw hw1 hh hh1 x).mpr h')
    simp only [TwoThirds.Move.map, if_neg hm]
    rw [halfFlow, HalfFlow_of_not_lt hs, sub_self, HalfFlow_toPlane_zero, add_zero]

end TwoThirds
