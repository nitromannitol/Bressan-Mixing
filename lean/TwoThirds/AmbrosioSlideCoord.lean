import TwoThirds.AmbrosioSlideBase

/-!
# The slide: coordinates on the plane

With `y = Y p = AmbrosioSlide_Y x y W h p` (centered coordinates of the center of the rectangle),
the scaled local coordinates are `U = (y₀ + W/2)/a`, `V = (y₁ + h/2)/h`, the level is
`AmbrosioSlide_levY y = lev (W/a) U V = min((h/2 - |y₁|)/h, (W/2 - |y₀|)/a)` and the time on the
level rectangle is `AmbrosioSlide_XiY y = sp (W/a) lev U V`.

* `AmbrosioSlide_psi_lev`: `ψ = h · max 0 lev`.
* `AmbrosioSlide_mem_rect`: `project p ∈ rect x y W h ↔ |y₀| < W/2 ∧ |y₁| < h/2`.
* `AmbrosioSlide_rep_fst/snd`, `AmbrosioSlide_project_eq`: inside, the local coordinates of
  `Move.slide` are `(y₀ + W/2, y₁ + h/2)`, and they determine the point of the torus.
* `AmbrosioSlide_XiY_bot/top/left/right`: the time on the four regions (sides of the level
  rectangles), affine in `y`.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

open Superexponential (Plane project)
open Superexponential.Ambrosio.Turn

/-- The scaled level of the centered point `y`. -/
def AmbrosioSlide_levY (W h a : ℝ) (y : Plane) : ℝ :=
  AmbrosioSlide_lev (W / a) ((y 0 + W / 2) / a) ((y 1 + h / 2) / h)

/-- The time of the centered point `y` on its level rectangle. -/
def AmbrosioSlide_XiY (W h a : ℝ) (y : Plane) : ℝ :=
  AmbrosioSlide_sp (W / a) (AmbrosioSlide_levY W h a y) ((y 0 + W / 2) / a) ((y 1 + h / 2) / h)

/-- The time of `p` on its level rectangle. -/
def AmbrosioSlide_Xi (x y W h a : ℝ) (p : Plane) : ℝ :=
  AmbrosioSlide_XiY W h a (AmbrosioSlide_Y x y W h p)

section
variable {W h a : ℝ}

theorem AmbrosioSlide_levY_eq (ha : 0 < a) (hh : 0 < h) (y : Plane) :
    AmbrosioSlide_levY W h a y = min ((h / 2 - |y 1|) / h) ((W / 2 - |y 0|) / a) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  unfold AmbrosioSlide_levY AmbrosioSlide_lev
  have e1 : min ((y 1 + h / 2) / h) (1 - (y 1 + h / 2) / h) = (h / 2 - |y 1|) / h := by
    rw [show (y 1 + h / 2) / h = 1 / 2 + y 1 / h by field_simp; ring1,
      show 1 - (1 / 2 + y 1 / h) = 1 / 2 - y 1 / h by ring, AmbrosioSlide_min_pm, abs_div,
      abs_of_pos hh]
    field_simp
  have e2 : min ((y 0 + W / 2) / a) (W / a - (y 0 + W / 2) / a) = (W / 2 - |y 0|) / a := by
    rw [show (y 0 + W / 2) / a = W / a / 2 + y 0 / a by ring1,
      show W / a - (W / a / 2 + y 0 / a) = W / a / 2 - y 0 / a by ring, AmbrosioSlide_min_pm,
      abs_div, abs_of_pos ha]
    ring1
  rw [e1, e2]

/-- `ψ = h · max 0 lev`. -/
theorem AmbrosioSlide_psi_lev (x y : ℝ) (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    AmbrosioSlide_psi x y W h a p = h * max 0 (AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h p)) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  rw [AmbrosioSlide_levY_eq ha hh, mul_max_of_nonneg _ _ hh.le, mul_min_of_nonneg _ _ hh.le,
    mul_zero]
  unfold AmbrosioSlide_psi AmbrosioSlide_m
  congr 2
  · field_simp
  · ring1

/-- The trapezoid condition in scaled coordinates. -/
theorem AmbrosioSlide_trap_iff (ha : 0 < a) (hh : 0 < h) (y : Plane) :
    (h / 2 - |y 1|) / h < (W / 2 - |y 0|) / a ↔ h / 2 - |y 1| < h * (W / 2 - |y 0|) / a := by
  rw [div_lt_div_iff₀ hh ha, lt_div_iff₀ ha]
  constructor <;> intro H <;> nlinarith

theorem AmbrosioSlide_tri_iff (ha : 0 < a) (hh : 0 < h) (y : Plane) :
    (W / 2 - |y 0|) / a < (h / 2 - |y 1|) / h ↔ h * (W / 2 - |y 0|) / a < h / 2 - |y 1| := by
  rw [div_lt_div_iff₀ ha hh, div_lt_iff₀ ha]
  constructor <;> intro H <;> nlinarith

/-! ### The time on the four regions -/

theorem AmbrosioSlide_XiY_bot (ha : 0 < a) (hh : 0 < h) {y : Plane} (h1 : y 1 < 0)
    (hT : (h / 2 - |y 1|) / h < (W / 2 - |y 0|) / a) :
    AmbrosioSlide_XiY W h a y = W / a - (h / 2 + y 1) / h - (y 0 + W / 2) / a := by
  have hl : AmbrosioSlide_levY W h a y = (h / 2 + y 1) / h := by
    rw [AmbrosioSlide_levY_eq ha hh, min_eq_left hT.le, abs_of_neg h1]; ring
  have e : AmbrosioSlide_levY W h a y = (y 1 + h / 2) / h := by rw [hl]; ring
  unfold AmbrosioSlide_XiY AmbrosioSlide_sp
  rw [if_pos e, hl]

theorem AmbrosioSlide_XiY_top (ha : 0 < a) (hh : 0 < h) {y : Plane} (h1 : 0 < y 1)
    (hT : (h / 2 - |y 1|) / h < (W / 2 - |y 0|) / a) :
    AmbrosioSlide_XiY W h a y = W / a + 1 - 5 * ((h / 2 - y 1) / h) + (y 0 + W / 2) / a := by
  have hh' := hh.ne'
  have hl : AmbrosioSlide_levY W h a y = (h / 2 - y 1) / h := by
    rw [AmbrosioSlide_levY_eq ha hh, min_eq_left hT.le, abs_of_pos h1]
  have hU : (W / 2 - |y 0|) / a ≤ (y 0 + W / 2) / a :=
    div_le_div_of_nonneg_right (by linarith [neg_abs_le (y 0)]) ha.le
  have n1 : (h / 2 - y 1) / h ≠ (y 1 + h / 2) / h := by
    intro e; rw [div_left_inj' hh'] at e; linarith
  have n2 : (h / 2 - y 1) / h ≠ (y 0 + W / 2) / a := by
    intro e; rw [abs_of_pos h1] at hT; linarith
  have e3 : (h / 2 - y 1) / h = 1 - (y 1 + h / 2) / h := by
    field_simp; ring1
  unfold AmbrosioSlide_XiY AmbrosioSlide_sp
  rw [hl, if_neg n1, if_neg n2, if_pos e3]

theorem AmbrosioSlide_XiY_left (ha : 0 < a) (hh : 0 < h) {y : Plane} (h0 : y 0 < 0)
    (hT : (W / 2 - |y 0|) / a < (h / 2 - |y 1|) / h) :
    AmbrosioSlide_XiY W h a y = W / a - 3 * ((W / 2 + y 0) / a) + (y 1 + h / 2) / h := by
  have hl : AmbrosioSlide_levY W h a y = (W / 2 + y 0) / a := by
    rw [AmbrosioSlide_levY_eq ha hh, min_eq_right hT.le, abs_of_neg h0]; ring
  have hV : (h / 2 - |y 1|) / h ≤ (y 1 + h / 2) / h :=
    div_le_div_of_nonneg_right (by linarith [neg_abs_le (y 1)]) hh.le
  have n1 : (W / 2 + y 0) / a ≠ (y 1 + h / 2) / h := by
    intro e; rw [abs_of_neg h0] at hT; rw [show W / 2 - -y 0 = W / 2 + y 0 by ring] at hT
    linarith
  have e2 : (W / 2 + y 0) / a = (y 0 + W / 2) / a := by ring
  unfold AmbrosioSlide_XiY AmbrosioSlide_sp
  rw [hl, if_neg n1, if_pos e2]

theorem AmbrosioSlide_XiY_right (ha : 0 < a) (hh : 0 < h) {y : Plane} (h0 : 0 < y 0)
    (hT : (W / 2 - |y 0|) / a < (h / 2 - |y 1|) / h) :
    AmbrosioSlide_XiY W h a y =
      2 * (W / a) + 2 - 7 * ((W / 2 - y 0) / a) - (y 1 + h / 2) / h := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  have hl : AmbrosioSlide_levY W h a y = (W / 2 - y 0) / a := by
    rw [AmbrosioSlide_levY_eq ha hh, min_eq_right hT.le, abs_of_pos h0]
  rw [abs_of_pos h0] at hT
  have hV : (h / 2 - |y 1|) / h ≤ (y 1 + h / 2) / h :=
    div_le_div_of_nonneg_right (by linarith [neg_abs_le (y 1)]) hh.le
  have hV' : (h / 2 - |y 1|) / h ≤ 1 - (y 1 + h / 2) / h := by
    rw [show 1 - (y 1 + h / 2) / h = (h / 2 - y 1) / h by
      field_simp; ring1]
    exact div_le_div_of_nonneg_right (by linarith [le_abs_self (y 1)]) hh.le
  have n1 : (W / 2 - y 0) / a ≠ (y 1 + h / 2) / h := fun e => by linarith
  have n2 : (W / 2 - y 0) / a ≠ (y 0 + W / 2) / a := by
    intro e; rw [div_left_inj' ha'] at e; linarith
  have n3 : (W / 2 - y 0) / a ≠ 1 - (y 1 + h / 2) / h := fun e => by linarith
  unfold AmbrosioSlide_XiY AmbrosioSlide_sp
  rw [hl, if_neg n1, if_neg n2, if_neg n3]

end

/-! ### The rectangle and the local coordinates of `Move.slide` -/

theorem AmbrosioSlide_mem_rect (x y : ℝ) {W h : ℝ} (hW : 0 < W) (hW1 : W ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (p : Plane) :
    project p ∈ rect x y W h ↔
      |AmbrosioSlide_Y x y W h p 0| < W / 2 ∧ |AmbrosioSlide_Y x y W h p 1| < h / 2 := by
  simp only [AmbrosioSlide_Y]
  rw [HalfFlow_mem_rect_iff hW hW1 hh hh1, AmbrosioHalf_supNorm x y hW hh, AmbrosioHalf_z,
    AmbrosioHalf_sup_S hW hh, max_lt_iff, div_lt_iff₀ hW, div_lt_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem AmbrosioSlide_rep_coe {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    rep (t : UnitAddCircle) = t := by
  unfold rep
  rw [AddCircle.equivIco_coe_eq (show t ∈ Ico (0 : ℝ) (0 + 1) from ⟨h0, by linarith⟩)]

theorem AmbrosioSlide_coe_fst (x y W h : ℝ) (p : Plane) :
    (project p).1 - (x : UnitAddCircle) =
      ((AmbrosioSlide_Y x y W h p 0 + W / 2 : ℝ) : UnitAddCircle) := by
  have c1 := HalfFlow_coe_fst x y W h p
  simp only [AmbrosioHalf_cen] at c1
  show ((p 0 : ℝ) : UnitAddCircle) - (x : UnitAddCircle) =
    ((ctr (x + W / 2) (y + h / 2) 0 p 0 + W / 2 : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, c1, AddCircle.coe_add]
  abel

theorem AmbrosioSlide_coe_snd (x y W h : ℝ) (p : Plane) :
    (project p).2 - (y : UnitAddCircle) =
      ((AmbrosioSlide_Y x y W h p 1 + h / 2 : ℝ) : UnitAddCircle) := by
  have c1 := HalfFlow_coe_snd x y W h p
  simp only [AmbrosioHalf_cen] at c1
  show ((p 1 : ℝ) : UnitAddCircle) - (y : UnitAddCircle) =
    ((ctr (x + W / 2) (y + h / 2) 0 p 1 + h / 2 : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, c1, AddCircle.coe_add]
  abel

/-- A point of the torus is determined by its local coordinates. -/
theorem AmbrosioSlide_project_eq (x y W h : ℝ) (p : Plane) :
    project p = pt (x + (AmbrosioSlide_Y x y W h p 0 + W / 2))
      (y + (AmbrosioSlide_Y x y W h p 1 + h / 2)) := by
  have c1 := AmbrosioSlide_coe_fst x y W h p
  have c2 := AmbrosioSlide_coe_snd x y W h p
  refine Prod.ext ?_ ?_
  · show (project p).1 = ((x + (AmbrosioSlide_Y x y W h p 0 + W / 2) : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, ← c1]; abel
  · show (project p).2 = ((y + (AmbrosioSlide_Y x y W h p 1 + h / 2) : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, ← c2]; abel

/-- Inside the rectangle, `Move.slide` acts on the local coordinates `(y₀ + W/2, y₁ + h/2)`. -/
theorem AmbrosioSlide_map_in (x y : ℝ) {W h : ℝ} (a : ℝ) (cw : Bool) (hW : 0 < W) (hW1 : W ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {p : Plane} (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2)
    (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2) :
    (Move.slide x y W h a cw).map (project p) =
      pt (x + (slideLocal W h a cw (AmbrosioSlide_Y x y W h p 0 + W / 2)
          (AmbrosioSlide_Y x y W h p 1 + h / 2)).1)
        (y + (slideLocal W h a cw (AmbrosioSlide_Y x y W h p 0 + W / 2)
          (AmbrosioSlide_Y x y W h p 1 + h / 2)).2) := by
  have hm := (AmbrosioSlide_mem_rect x y hW hW1 hh hh1 p).2 ⟨h0, h1⟩
  have a0 := abs_lt.1 h0
  have a1 := abs_lt.1 h1
  have r1 : rep ((project p).1 - (x : UnitAddCircle)) = AmbrosioSlide_Y x y W h p 0 + W / 2 := by
    rw [AmbrosioSlide_coe_fst x y W h p]; exact AmbrosioSlide_rep_coe (by linarith) (by linarith)
  have r2 : rep ((project p).2 - (y : UnitAddCircle)) = AmbrosioSlide_Y x y W h p 1 + h / 2 := by
    rw [AmbrosioSlide_coe_snd x y W h p]; exact AmbrosioSlide_rep_coe (by linarith) (by linarith)
  simp only [Move.map, if_pos hm]
  rw [r1, r2]

/-- Outside the rectangle `Move.slide` is the identity. -/
theorem AmbrosioSlide_map_out (x y : ℝ) {W h : ℝ} (a : ℝ) (cw : Bool) (hW : 0 < W) (hW1 : W ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) {p : Plane}
    (hout : W / 2 ≤ |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 ≤ |AmbrosioSlide_Y x y W h p 1|) :
    (Move.slide x y W h a cw).map (project p) = project p := by
  have hm : project p ∉ rect x y W h := fun hm => by
    obtain ⟨h0, h1⟩ := (AmbrosioSlide_mem_rect x y hW hW1 hh hh1 p).1 hm
    rcases hout with e | e <;> linarith
  simp only [Move.map, if_neg hm]

end TwoThirds
