import TwoThirds.AmbrosioHalfStabHam
import TwoThirds.Slide

/-!
# The Hamiltonian of the slide (tex 445-449), first part

The slide `Move.slide x y W h a cw` acts on `rect x y W h = (x, x + W) × (y, y + h)`: the corner is
`(x, y)` (Statements l. 77-79, 145-152). With `Y = ctr (x + W/2) (y + h/2) 0`, the centered
coordinates of its center in `[-1/2, 1/2)²` (`AmbrosioSlide_Y`), the `ψ` of tex 447 is
`ψ = max(0, min(h/2 - |Y₁|, h(W/2 - |Y₀|)/a))` (`AmbrosioSlide_psi`): on the closed rectangle it is
`min{x₂ - β, β + h - x₂, h(x₁ - α)/a, h(α + W - x₁)/a}`, which is `slideLev` of the local coordinates
`(Y₀ + W/2, Y₁ + h/2)` (`AmbrosioSlide_psi_eq`), and outside it the minimum is negative, so `ψ = 0`.
`H = a ψ` (`AmbrosioSlide_H`).

* `AmbrosioSlide_lipschitz`: `H` is `(a + h)`-Lipschitz (`|Yᵢ|` is a distance on the circle, so it
  is `1`-Lipschitz, `AmbrosioSlide_abs_lip`); `AmbrosioSlide_periodic`: `H` is `ℤ²`-periodic.
* The line derivatives of the active piece of the minimum: `AmbrosioSlide_lineDeriv_trap` (the
  trapezoids, `∂H = -a σ e₁`, `σ = sign Y₁`), `AmbrosioSlide_lineDeriv_tri` (the triangles,
  `∂H = -h σ e₀`, `σ = sign Y₀`), `AmbrosioSlide_lineDeriv_out` (outside the rectangle, `0`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project lattice)
open Superexponential.Ambrosio (mollify IsFlow)
open Superexponential.Ambrosio.Turn

/-- The centered coordinates of the center `(x + W/2, y + h/2)` of `rect x y W h`. -/
def AmbrosioSlide_Y (x y W h : ℝ) (p : Plane) : Plane := ctr (x + W / 2) (y + h / 2) 0 p

/-- The minimum of tex 447 in centered coordinates: `min(h/2 - |Y₁|, h(W/2 - |Y₀|)/a)`. -/
def AmbrosioSlide_m (x y W h a : ℝ) (p : Plane) : ℝ :=
  min (h / 2 - |AmbrosioSlide_Y x y W h p 1|) (h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a)

/-- The `ψ` of tex 447: the minimum on the rectangle, `0` outside. -/
def AmbrosioSlide_psi (x y W h a : ℝ) (p : Plane) : ℝ := max 0 (AmbrosioSlide_m x y W h a p)

/-- The Hamiltonian `H = a ψ` of the slide. -/
def AmbrosioSlide_H (x y W h a : ℝ) (p : Plane) : ℝ := a * AmbrosioSlide_psi x y W h a p

theorem AmbrosioSlide_min_pm (c t : ℝ) : min (c + t) (c - t) = c - |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, min_eq_right (by linarith)]
  · rw [abs_of_nonpos ht, min_eq_left (by linarith)]; ring

/-- On the closed rectangle, `ψ` is the level `slideLev` of the local coordinates (tex 447). -/
theorem AmbrosioSlide_psi_eq (x y W : ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (p : Plane)
    (h0 : |AmbrosioSlide_Y x y W h p 0| ≤ W / 2) (h1 : |AmbrosioSlide_Y x y W h p 1| ≤ h / 2) :
    AmbrosioSlide_psi x y W h a p =
      slideLev W h a (AmbrosioSlide_Y x y W h p 0 + W / 2) (AmbrosioSlide_Y x y W h p 1 + h / 2) := by
  unfold AmbrosioSlide_psi AmbrosioSlide_m slideLev
  generalize AmbrosioSlide_Y x y W h p 0 = Y0 at h0 ⊢
  generalize AmbrosioSlide_Y x y W h p 1 = Y1 at h1 ⊢
  have e1 : min (Y1 + h / 2) (h - (Y1 + h / 2)) = h / 2 - |Y1| := by
    rw [show Y1 + h / 2 = h / 2 + Y1 by ring, show h - (h / 2 + Y1) = h / 2 - Y1 by ring]
    exact AmbrosioSlide_min_pm _ _
  have e2 : min (h * (Y0 + W / 2) / a) (h * (W - (Y0 + W / 2)) / a) = h * (W / 2 - |Y0|) / a := by
    rw [show h * (Y0 + W / 2) / a = h / a * (W / 2) + h / a * Y0 by ring,
      show h * (W - (Y0 + W / 2)) / a = h / a * (W / 2) - h / a * Y0 by ring,
      AmbrosioSlide_min_pm, abs_mul, abs_of_pos (div_pos hh ha)]
    ring
  rw [e1, e2]
  exact max_eq_right (le_min (by linarith) (div_nonneg (mul_nonneg hh.le (by linarith)) ha.le))

/-! ### Lipschitz and periodic -/

theorem AmbrosioSlide_abs_lip (x y W h : ℝ) (i : Fin 2) (p q : Plane) :
    abs (|AmbrosioSlide_Y x y W h p i| - |AmbrosioSlide_Y x y W h q i|) ≤ ‖p - q‖ := by
  simp only [AmbrosioSlide_Y, AmbrosioHalf_abs_ctr]
  have := abs_wave_sub_le (p i - liftCenter (x + W / 2) (y + h / 2) 0 i)
    (q i - liftCenter (x + W / 2) (y + h / 2) 0 i)
  rw [sub_sub_sub_cancel_right] at this
  exact this.trans (by simpa using abs_apply_le_norm (p - q) i)

theorem AmbrosioSlide_abs_cont (x y W h : ℝ) (i : Fin 2) :
    Continuous fun p => |AmbrosioSlide_Y x y W h p i| := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact AmbrosioSlide_abs_lip x y W h i p q

theorem AmbrosioSlide_m_cont (x y W h a : ℝ) : Continuous (AmbrosioSlide_m x y W h a) := by
  show Continuous fun p => min (h / 2 - |AmbrosioSlide_Y x y W h p 1|)
    (h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a)
  exact (continuous_const.sub (AmbrosioSlide_abs_cont x y W h 1)).min
    ((continuous_const.mul (continuous_const.sub (AmbrosioSlide_abs_cont x y W h 0))).div_const a)

/-- **`H` is `(a + h)`-Lipschitz.** -/
theorem AmbrosioSlide_lipschitz (x y W : ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    LipschitzWith (a + h).toNNReal (AmbrosioSlide_H x y W h a) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
  have k0 := AmbrosioSlide_abs_lip x y W h 0 p q
  have k1 := AmbrosioSlide_abs_lip x y W h 1 p q
  simp only [AmbrosioSlide_H, AmbrosioSlide_psi, AmbrosioSlide_m]
  generalize |AmbrosioSlide_Y x y W h p 0| = P0 at k0 ⊢
  generalize |AmbrosioSlide_Y x y W h q 0| = Q0 at k0 ⊢
  generalize |AmbrosioSlide_Y x y W h p 1| = P1 at k1 ⊢
  generalize |AmbrosioSlide_Y x y W h q 1| = Q1 at k1 ⊢
  generalize ‖p - q‖ = d at k0 k1 ⊢
  have hd : 0 ≤ d := (abs_nonneg _).trans k0
  have hha : 0 < h / a := div_pos hh ha
  have hX : |(h / 2 - P1) - (h / 2 - Q1)| ≤ d := by
    rw [show (h / 2 - P1) - (h / 2 - Q1) = -(P1 - Q1) by ring, abs_neg]; exact k1
  have hY : |h * (W / 2 - P0) / a - h * (W / 2 - Q0) / a| ≤ h / a * d := by
    rw [show h * (W / 2 - P0) / a - h * (W / 2 - Q0) / a = -(h / a * (P0 - Q0)) by ring, abs_neg,
      abs_mul, abs_of_pos hha]
    exact mul_le_mul_of_nonneg_left k0 hha.le
  have hψ : |max 0 (min (h / 2 - P1) (h * (W / 2 - P0) / a)) -
      max 0 (min (h / 2 - Q1) (h * (W / 2 - Q0) / a))| ≤ d + h / a * d := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]; exact add_nonneg hd (mul_nonneg hha.le hd)
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · linarith [mul_nonneg hha.le hd]
      · linarith
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  have ha' := ha.ne'
  calc a * |max 0 (min (h / 2 - P1) (h * (W / 2 - P0) / a)) -
        max 0 (min (h / 2 - Q1) (h * (W / 2 - Q0) / a))|
      ≤ a * (d + h / a * d) := mul_le_mul_of_nonneg_left hψ ha.le
    _ = (a + h) * d := by field_simp

theorem AmbrosioSlide_Y_add_lattice (x y W h : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    AmbrosioSlide_Y x y W h (p + lattice k) = AmbrosioSlide_Y x y W h p := by
  ext i
  simp only [AmbrosioSlide_Y, ctr_apply]
  have e : (p + lattice k) i - liftCenter (x + W / 2) (y + h / 2) 0 i =
      (p i - liftCenter (x + W / 2) (y + h / 2) 0 i) + ((k i : ℤ) : ℝ) := by
    simp [lattice]; ring
  rw [e, round_add_intCast]
  push_cast
  ring

/-- **`H` is `ℤ²`-periodic**, a function on the torus. -/
theorem AmbrosioSlide_periodic (x y W h a : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    AmbrosioSlide_H x y W h a (p + lattice k) = AmbrosioSlide_H x y W h a p := by
  simp only [AmbrosioSlide_H, AmbrosioSlide_psi, AmbrosioSlide_m, AmbrosioSlide_Y_add_lattice]

/-! ### Line derivatives of the active piece -/

/-- Inside the rectangle the centered coordinates move by translation. -/
theorem AmbrosioSlide_near (x y : ℝ) {W h : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1) {p : Plane} (v : Plane)
    (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2) (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), AmbrosioSlide_Y x y W h (p + t • v) = AmbrosioSlide_Y x y W h p + t • v := by
  simp only [AmbrosioSlide_Y] at h0 h1 ⊢
  have hs : sup (ctr (x + W / 2) (y + h / 2) 0 p) < 1 / 2 := by
    simp only [sup]
    exact max_lt (by linarith) (by linarith)
  exact AmbrosioHalfStab_near _ _ hs

theorem AmbrosioSlide_deriv_affine (k m c d : ℝ) :
    HasDerivAt (fun t : ℝ => k * (m - (c + t * d))) (-(k * d)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add c
  have h2 := (h1.const_sub m).const_mul k
  rw [show -(k * d) = k * -d by ring]
  exact h2

theorem AmbrosioSlide_lineDeriv_of_eventually {F : Plane → ℝ} {p v : Plane} {k m c d : ℝ}
    (hF : (fun t : ℝ => F (p + t • v)) =ᶠ[𝓝 0] fun t => k * (m - (c + t * d))) :
    lineDeriv ℝ F p v = -(k * d) := by
  unfold lineDeriv
  rw [hF.deriv_eq, (AmbrosioSlide_deriv_affine k m c d).deriv]

theorem AmbrosioSlide_abs_sigma {σ r : ℝ} (hσ : |σ| = 1) (h : 0 < σ * r) : |r| = σ * r := by
  rw [← abs_of_pos h, abs_mul, hσ, one_mul]

/-- **The trapezoids** `h/2 - |Y₁| < h(W/2 - |Y₀|)/a` inside the rectangle, with `σ = ±1` the sign of
`Y₁`: `∂ᵥH = -a σ v₁`. -/
theorem AmbrosioSlide_lineDeriv_trap (x y : ℝ) {W h a : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1)
    {p : Plane} (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2)
    (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2)
    (hT : h / 2 - |AmbrosioSlide_Y x y W h p 1| < h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a)
    {σ : ℝ} (hσ : |σ| = 1) (hs : 0 < σ * AmbrosioSlide_Y x y W h p 1) (v : Plane) :
    lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v = -(a * (σ * v 1)) := by
  have g0 : Continuous fun t : ℝ => AmbrosioSlide_Y x y W h p 0 + t * v 0 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have g1 : Continuous fun t : ℝ => AmbrosioSlide_Y x y W h p 1 + t * v 1 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), h / 2 - |AmbrosioSlide_Y x y W h p 1 + t * v 1| <
      h * (W / 2 - |AmbrosioSlide_Y x y W h p 0 + t * v 0|) / a := by
    have f1 : Continuous fun t : ℝ => h / 2 - |AmbrosioSlide_Y x y W h p 1 + t * v 1| :=
      continuous_const.sub g1.abs
    have f2 : Continuous fun t : ℝ => h * (W / 2 - |AmbrosioSlide_Y x y W h p 0 + t * v 0|) / a :=
      (continuous_const.mul (continuous_const.sub g0.abs)).div_const a
    exact f1.continuousAt.eventually_lt f2.continuousAt (by simpa using hT)
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < σ * (AmbrosioSlide_Y x y W h p 1 + t * v 1) :=
    continuousAt_const.eventually_lt (continuous_const.mul g1).continuousAt (by simpa using hs)
  have c3 : ∀ᶠ t in 𝓝 (0 : ℝ), |AmbrosioSlide_Y x y W h p 1 + t * v 1| < h / 2 :=
    g1.abs.continuousAt.eventually_lt continuousAt_const (by simpa using h1)
  have hF : (fun t : ℝ => AmbrosioSlide_H x y W h a (p + t • v)) =ᶠ[𝓝 0]
      fun t => a * (h / 2 - (σ * AmbrosioSlide_Y x y W h p 1 + t * (σ * v 1))) := by
    filter_upwards [AmbrosioSlide_near x y hW1 hh1 v h0 h1, c1, c2, c3] with t ht e1 e2 e3
    have hab : |AmbrosioSlide_Y x y W h p 1 + t * v 1| =
        σ * AmbrosioSlide_Y x y W h p 1 + t * (σ * v 1) := by
      rw [AmbrosioSlide_abs_sigma hσ e2]; ring
    have e4 : 0 ≤ h / 2 - |AmbrosioSlide_Y x y W h p 1 + t * v 1| := by linarith
    simp only [AmbrosioSlide_H, AmbrosioSlide_psi, AmbrosioSlide_m, ht, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [min_eq_left e1.le, max_eq_right e4, hab]
  exact AmbrosioSlide_lineDeriv_of_eventually hF

/-- **The triangles** `h(W/2 - |Y₀|)/a < h/2 - |Y₁|` inside the rectangle, with `σ = ±1` the sign
of `Y₀`: `∂ᵥH = -h σ v₀`. -/
theorem AmbrosioSlide_lineDeriv_tri (x y : ℝ) {W h a : ℝ} (hW1 : W ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) {p : Plane} (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2)
    (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2)
    (hT : h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a < h / 2 - |AmbrosioSlide_Y x y W h p 1|)
    {σ : ℝ} (hσ : |σ| = 1) (hs : 0 < σ * AmbrosioSlide_Y x y W h p 0) (v : Plane) :
    lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v = -(h * (σ * v 0)) := by
  have g0 : Continuous fun t : ℝ => AmbrosioSlide_Y x y W h p 0 + t * v 0 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have g1 : Continuous fun t : ℝ => AmbrosioSlide_Y x y W h p 1 + t * v 1 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), h * (W / 2 - |AmbrosioSlide_Y x y W h p 0 + t * v 0|) / a <
      h / 2 - |AmbrosioSlide_Y x y W h p 1 + t * v 1| := by
    have f1 : Continuous fun t : ℝ => h / 2 - |AmbrosioSlide_Y x y W h p 1 + t * v 1| :=
      continuous_const.sub g1.abs
    have f2 : Continuous fun t : ℝ => h * (W / 2 - |AmbrosioSlide_Y x y W h p 0 + t * v 0|) / a :=
      (continuous_const.mul (continuous_const.sub g0.abs)).div_const a
    exact f2.continuousAt.eventually_lt f1.continuousAt (by simpa using hT)
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < σ * (AmbrosioSlide_Y x y W h p 0 + t * v 0) :=
    continuousAt_const.eventually_lt (continuous_const.mul g0).continuousAt (by simpa using hs)
  have c3 : ∀ᶠ t in 𝓝 (0 : ℝ), |AmbrosioSlide_Y x y W h p 0 + t * v 0| < W / 2 :=
    g0.abs.continuousAt.eventually_lt continuousAt_const (by simpa using h0)
  have hF : (fun t : ℝ => AmbrosioSlide_H x y W h a (p + t • v)) =ᶠ[𝓝 0]
      fun t => h * (W / 2 - (σ * AmbrosioSlide_Y x y W h p 0 + t * (σ * v 0))) := by
    filter_upwards [AmbrosioSlide_near x y hW1 hh1 v h0 h1, c1, c2, c3] with t ht e1 e2 e3
    have hab : |AmbrosioSlide_Y x y W h p 0 + t * v 0| =
        σ * AmbrosioSlide_Y x y W h p 0 + t * (σ * v 0) := by
      rw [AmbrosioSlide_abs_sigma hσ e2]; ring
    have e4 : 0 ≤ h * (W / 2 - |AmbrosioSlide_Y x y W h p 0 + t * v 0|) / a :=
      div_nonneg (mul_nonneg hh.le (by linarith)) ha.le
    simp only [AmbrosioSlide_H, AmbrosioSlide_psi, AmbrosioSlide_m, ht, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [min_eq_right e1.le, max_eq_right e4, hab]
    have ha' := ha.ne'
    field_simp
  exact AmbrosioSlide_lineDeriv_of_eventually hF

/-- **Outside the closed rectangle** `H` vanishes near `p`. -/
theorem AmbrosioSlide_lineDeriv_out (x y W h : ℝ) {a : ℝ} (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hout : W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1|)
    (v : Plane) : lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v = 0 := by
  have hc : Continuous fun t : ℝ => AmbrosioSlide_m x y W h a (p + t • v) :=
    (AmbrosioSlide_m_cont x y W h a).comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : AmbrosioSlide_m x y W h a (p + (0 : ℝ) • v) < 0 := by
    rw [zero_smul, add_zero]
    unfold AmbrosioSlide_m
    rcases hout with ho | ho
    · exact min_lt_of_right_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (by linarith)) ha)
    · exact min_lt_of_left_lt (by linarith)
  have hev := hc.continuousAt.eventually_lt continuousAt_const h0
  have hF : (fun t : ℝ => AmbrosioSlide_H x y W h a (p + t • v)) =ᶠ[𝓝 0]
      fun t => (0 : ℝ) * (0 - (0 + t * 0)) := by
    filter_upwards [hev] with t ht
    have ht' : AmbrosioSlide_m x y W h a (p + t • v) ≤ 0 := ht.le
    simp only [AmbrosioSlide_H, AmbrosioSlide_psi, max_eq_left ht']
    ring
  exact (AmbrosioSlide_lineDeriv_of_eventually hF).trans (by ring)

end TwoThirds
