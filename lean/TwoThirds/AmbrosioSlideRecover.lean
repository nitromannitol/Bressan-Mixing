import TwoThirds.AmbrosioSlidePhase

/-!
# The slide: from the time on the level rectangle to `Move.slide`

`AmbrosioSlide_recover`: if `z` and `q` lie on the same level `C ∈ (0, min(1/2, W/(2a)))` and the
time of `q` is that of `z` plus `σ = ±1` (`σ = 1` iff `cw`) modulo a turn `P = 2W/a + 2 - 8C`, then
`project q` is the slide of `project z`. This is where the time-one map of the flow is checked
against `slideLocal` (Statements l. 103-122): `slideLocal` moves the time `slidePhase` by `±1`
modulo `slidePer` and returns `slidePos`, and `slidePos` inverts `slidePhase` on the level
(`AmbrosioSlide_pos_phase`).
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (Plane project)

/-- The sign of the slide: `1` if clockwise. -/
def AmbrosioSlide_sg (cw : Bool) : ℝ := if cw then 1 else -1

/-- The Hamiltonian with the orientation of the slide. -/
def AmbrosioSlide_Hs (x y W h a : ℝ) (cw : Bool) (p : Plane) : ℝ :=
  AmbrosioSlide_sg cw * AmbrosioSlide_H x y W h a p

section
variable {W h a : ℝ}

/-- The level and the time of a centered point of level `C`, in the units of `slideLocal`. -/
theorem AmbrosioSlide_level_facts (ha : 0 < a) (hh : 0 < h) {C : ℝ} {yv : Plane}
    (e : AmbrosioSlide_levY W h a yv = C) :
    h * C ≤ yv 1 + h / 2 ∧ h * C ≤ h - (yv 1 + h / 2) ∧ a * (h * C) / h ≤ yv 0 + W / 2 ∧
      a * (h * C) / h ≤ W - (yv 0 + W / 2) ∧
      (h * C = yv 1 + h / 2 ∨ h * C = h - (yv 1 + h / 2) ∨ a * (h * C) / h = yv 0 + W / 2 ∨
        a * (h * C) / h = W - (yv 0 + W / 2)) ∧
      slideLev W h a (yv 0 + W / 2) (yv 1 + h / 2) = h * C ∧
      slidePhase W h a (h * C) (yv 0 + W / 2) (yv 1 + h / 2) = AmbrosioSlide_XiY W h a yv := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  have e' : AmbrosioSlide_lev (W / a) ((yv 0 + W / 2) / a) ((yv 1 + h / 2) / h) = C := e
  obtain ⟨b1, b2, b3, b4⟩ := AmbrosioSlide_lev_le (W / a) ((yv 0 + W / 2) / a) ((yv 1 + h / 2) / h)
  rw [e'] at b1 b2 b3 b4
  have iV : h * ((yv 1 + h / 2) / h) = yv 1 + h / 2 := by field_simp
  have iU : a * ((yv 0 + W / 2) / a) = yv 0 + W / 2 := by field_simp
  have iW : a * (W / a) = W := by field_simp
  have iL : a * (h * C) / h = a * C := by field_simp
  have m1 := mul_le_mul_of_nonneg_left b1 hh.le
  have m2 := mul_le_mul_of_nonneg_left b2 hh.le
  have m3 := mul_le_mul_of_nonneg_left b3 ha.le
  have m4 := mul_le_mul_of_nonneg_left b4 ha.le
  rw [mul_sub, iV, mul_one] at m2
  rw [iU] at m3
  rw [mul_sub, iU, iW] at m4
  rw [iV] at m1
  refine ⟨m1, by linarith, by rw [iL]; exact m3, by rw [iL]; linarith, ?_, ?_, ?_⟩
  · rcases AmbrosioSlide_lev_cases (W / a) ((yv 0 + W / 2) / a) ((yv 1 + h / 2) / h) with
      c | c | c | c <;> rw [e'] at c
    · left; rw [c, iV]
    · right; left; rw [c, mul_sub, iV, mul_one]
    · right; right; left; rw [iL, c, iU]
    · right; right; right; rw [iL, c, mul_sub, iU, iW]
  · rw [AmbrosioSlide_slideLev_eq ha hh, e']
  · rw [AmbrosioSlide_phase_eq ha hh, show h * C / h = C by field_simp]
    unfold AmbrosioSlide_XiY
    rw [e]

end

/-- **Recovery of the slide from the time.** -/
theorem AmbrosioSlide_recover (x y : ℝ) {W h a : ℝ} (cw : Bool) (hW : 0 < W) (hW1 : W ≤ 1)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h ≤ 1) {C : ℝ} (hC0 : 0 < C) (hC1 : 2 * C < 1)
    (hC2 : 2 * C < W / a) {z q : Plane}
    (ez : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h z) = C)
    (eq : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h q) = C) (n : ℤ)
    (hΞ : AmbrosioSlide_Xi x y W h a q =
      AmbrosioSlide_Xi x y W h a z + AmbrosioSlide_sg cw + n * (2 * (W / a) + 2 - 8 * C)) :
    project q = (Move.slide x y W h a cw).map (project z) := by
  have ha' := ha.ne'
  have hh' := hh.ne'
  obtain ⟨z1, z2, z3, z4, z5, zlev, zph⟩ := AmbrosioSlide_level_facts ha hh ez
  obtain ⟨q1, q2, q3, q4, q5, qlev, qph⟩ := AmbrosioSlide_level_facts ha hh eq
  obtain ⟨bz0, bz1⟩ := AmbrosioSlide_bound_of_lev ha hh ez
  have hc0 : 0 < h * C := mul_pos hh hC0
  have hWa : 2 * a * C < W := by
    have := (lt_div_iff₀ ha).1 hC2; linarith
  have hthp : 0 < slideTh W h a (h * C) := by
    unfold slideTh
    rw [show a * (h * C) / h = a * C by field_simp]
    exact div_pos (by linarith) ha
  have htvp : 0 < slideTv h (h * C) := by
    unfold slideTv
    exact div_pos (by nlinarith) hh
  have hPe : slidePer W h a (h * C) = 2 * (W / a) + 2 - 8 * C := by
    rw [AmbrosioSlide_per_eq ha hh, show h * C / h = C by field_simp]
  have hP : 0 < slidePer W h a (h * C) := by rw [hPe]; linarith
  obtain ⟨p0, pP, hpos⟩ := AmbrosioSlide_pos_phase ha hh hc0 hthp htvp q1 q2 q3 q4 q5
  rw [qph] at p0 pP hpos
  have hfr := AmbrosioSlide_fract_of hP p0 pP n
    (t := slidePhase W h a (h * C) (AmbrosioSlide_Y x y W h z 0 + W / 2)
      (AmbrosioSlide_Y x y W h z 1 + h / 2) + AmbrosioSlide_sg cw) (by
    change AmbrosioSlide_Xi x y W h a q = _
    rw [zph, hPe]
    exact hΞ)
  have hsg : ∀ s : ℝ, (if cw then s + 1 else s - 1) = s + AmbrosioSlide_sg cw := by
    intro s; cases cw <;> simp [AmbrosioSlide_sg, sub_eq_add_neg]
  have hloc : slideLocal W h a cw (AmbrosioSlide_Y x y W h z 0 + W / 2)
      (AmbrosioSlide_Y x y W h z 1 + h / 2) =
      (AmbrosioSlide_Y x y W h q 0 + W / 2, AmbrosioSlide_Y x y W h q 1 + h / 2) := by
    rw [slideLocal_eq, zlev, if_neg hP.ne', hsg, ← hfr]
    exact hpos
  have hz0 : |AmbrosioSlide_Y x y W h z 0| < W / 2 := by nlinarith
  have hz1 : |AmbrosioSlide_Y x y W h z 1| < h / 2 := by nlinarith
  rw [AmbrosioSlide_map_in x y a cw hW hW1 hh hh1 hz0 hz1, hloc]
  exact AmbrosioSlide_project_eq x y W h q

end TwoThirds
