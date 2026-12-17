import TwoThirds.AmbrosioSlideDeriv

/-!
# The slide: the phase

`AmbrosioSlide_E x y W h a P p = exp(i (2π/P) Ξ(p))`, where `Ξ = AmbrosioSlide_Xi` is the time on
the level rectangle and `P` the time of a turn. Along a Lipschitz curve that stays on one level
`C ∈ (0, min(1/2, W/(2a)))`, with `P = 2W/a + 2 - 8C`, the phase is Lipschitz
(`AmbrosioSlide_E_lip`): two nearby points of the curve have the same centered displacement as in
the plane, so their times differ by at most `2(1/a + 1/h)` times their distance modulo `P`
(`AmbrosioSlide_sp_close`), and `θ ↦ exp(iθ)` is `1`-Lipschitz (`AmbrosioSlide_expI_lip`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project)
open Superexponential.Ambrosio.Turn

/-- The phase `exp(i (2π/P) Ξ)`. -/
def AmbrosioSlide_E (x y W h a P : ℝ) (p : Plane) : ℂ :=
  Complex.exp (((2 * Real.pi / P * AmbrosioSlide_Xi x y W h a p : ℝ) : ℂ) * Complex.I)

theorem AmbrosioSlide_norm_E (x y W h a P : ℝ) (p : Plane) : ‖AmbrosioSlide_E x y W h a P p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem AmbrosioSlide_expI_lip (θ θ' : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ' : ℂ) * Complex.I)‖ ≤ |θ - θ'| := by
  have hlip : LipschitzWith 1 (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => ?_) (fun t => ?_)
    · fun_prop
    · have h := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
      rw [h.deriv, nnnorm_mul]
      have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖₊ = 1 := by
        ext; simp
      have h2 : ‖((1 : ℝ) : ℂ) * Complex.I‖₊ = 1 := by ext; simp
      rw [h1, h2, one_mul]
  have := hlip.dist_le_mul θ θ'
  rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul] at this

theorem AmbrosioSlide_expI_period (θ κ P : ℝ) (hκ : κ * P = 2 * Real.pi) (k : ℤ) :
    Complex.exp (((κ * (θ + k * P) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((κ * θ : ℝ) : ℂ) * Complex.I) := by
  have e : (((κ * (θ + k * P) : ℝ) : ℂ) * Complex.I) =
      ((κ * θ : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have : ((κ * (θ + k * P) : ℝ) : ℂ) = ((κ * θ : ℝ) : ℂ) + (k : ℂ) * ((κ * P : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hκ]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- On the level `C > 0`, the centered coordinates stay `aC` and `hC` inside the rectangle. -/
theorem AmbrosioSlide_bound_of_lev {W h a : ℝ} (ha : 0 < a) (hh : 0 < h) {C : ℝ} {y : Plane}
    (e : AmbrosioSlide_levY W h a y = C) : |y 0| ≤ W / 2 - a * C ∧ |y 1| ≤ h / 2 - h * C := by
  rw [AmbrosioSlide_levY_eq ha hh] at e
  have b1 : C ≤ (h / 2 - |y 1|) / h := by rw [← e]; exact min_le_left _ _
  have b2 : C ≤ (W / 2 - |y 0|) / a := by rw [← e]; exact min_le_right _ _
  rw [le_div_iff₀ hh] at b1
  rw [le_div_iff₀ ha] at b2
  constructor <;> linarith

/-- **The phase is Lipschitz along a Lipschitz curve on one level.** -/
theorem AmbrosioSlide_E_lip (x y : ℝ) {W h a : ℝ} (ha : 0 < a) (hh : 0 < h) (hW1 : W ≤ 1)
    (hh1 : h ≤ 1) {γ : ℝ → Plane} {Lsp C : ℝ} (hL : 0 < Lsp) (hC0 : 0 < C) (hC1 : 2 * C < 1)
    (hC2 : 2 * C < W / a)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ s‖ ≤ Lsp * |t - s|)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1,
      AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ t)) = C) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun t => AmbrosioSlide_E x y W h a (2 * (W / a) + 2 - 8 * C) (γ t)) (Icc 0 1) := by
  set P := 2 * (W / a) + 2 - 8 * C with hPdef
  have hP : 0 < P := by linarith
  set κ := 2 * Real.pi / P with hκdef
  have hκ : 0 < κ := div_pos (by positivity) hP
  have hκP : κ * P = 2 * Real.pi := div_mul_cancel₀ _ hP.ne'
  set r := max (W / 2 - a * C) (h / 2 - h * C) with hr
  have hr2 : r < 1 / 2 := max_lt (by nlinarith) (by nlinarith)
  have hYle : ∀ u ∈ Icc (0 : ℝ) 1, sup (ctr (x + W / 2) (y + h / 2) 0 (γ u)) ≤ r := by
    intro u hu
    obtain ⟨b0, b1⟩ := AmbrosioSlide_bound_of_lev ha hh (hlev u hu)
    simp only [sup]
    exact max_le_max b0 b1
  set M := 1 / a + 1 / h with hM
  have hM0 : 0 < M := by positivity
  set m := min (1 - 2 * C) (W / a - 2 * C) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  set Δ := min (m / (2 * Lsp * M)) ((1 - 2 * r) / (2 * Lsp)) with hΔ
  have hΔ0 : 0 < Δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hΔ1 : Δ ≤ m / (2 * Lsp * M) := min_le_left _ _
  have hΔ2 : Δ ≤ (1 - 2 * r) / (2 * Lsp) := min_le_right _ _
  set K : ℝ := max (2 * κ * M * Lsp) (2 / Δ) with hK
  have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq]
  by_cases hst : |s - t| < Δ
  · have hd : ‖γ s - γ t‖ ≤ Lsp * |s - t| := hγ t ht s hs
    have hsm : Lsp * |s - t| < Lsp * Δ := mul_lt_mul_of_pos_left hst hL
    have hLΔ1 : M * (Lsp * Δ) ≤ m / 2 := by
      have e : M * (Lsp * (m / (2 * Lsp * M))) = m / 2 := by field_simp
      calc M * (Lsp * Δ) ≤ M * (Lsp * (m / (2 * Lsp * M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ1 hL.le) hM0.le
        _ = m / 2 := e
    have hLΔ2 : Lsp * Δ ≤ (1 - 2 * r) / 2 := by
      have e : Lsp * ((1 - 2 * r) / (2 * Lsp)) = (1 - 2 * r) / 2 := by field_simp
      calc Lsp * Δ ≤ Lsp * ((1 - 2 * r) / (2 * Lsp)) := mul_le_mul_of_nonneg_left hΔ2 hL.le
        _ = (1 - 2 * r) / 2 := e
    have hsmall : ‖γ s - γ t‖ < 1 - 2 * r := by linarith
    have hz := ctr_sub_eq (hYle s hs) (hYle t ht) hsmall
    have hcomp : ∀ i : Fin 2, AmbrosioSlide_Y x y W h (γ s) i - AmbrosioSlide_Y x y W h (γ t) i =
        (γ s - γ t) i := by
      intro i
      have := congrArg (fun v : Plane => v i) hz
      simp only [PiLp.sub_apply] at this ⊢
      exact this
    set d := M * ‖γ s - γ t‖ with hdd
    have hnd : 0 ≤ ‖γ s - γ t‖ := norm_nonneg _
    have hdU : |(AmbrosioSlide_Y x y W h (γ s) 0 + W / 2) / a -
        (AmbrosioSlide_Y x y W h (γ t) 0 + W / 2) / a| ≤ d := by
      rw [← sub_div, show AmbrosioSlide_Y x y W h (γ s) 0 + W / 2 -
          (AmbrosioSlide_Y x y W h (γ t) 0 + W / 2) = (γ s - γ t) 0 by rw [← hcomp 0]; ring,
        abs_div, abs_of_pos ha, div_le_iff₀ ha]
      have := abs_apply_le_norm (γ s - γ t) 0
      have : 0 ≤ 1 / h * ‖γ s - γ t‖ * a := by positivity
      have e : M * ‖γ s - γ t‖ * a = ‖γ s - γ t‖ + 1 / h * ‖γ s - γ t‖ * a := by
        rw [hM]; field_simp
      rw [hdd, e]; linarith
    have hdV : |(AmbrosioSlide_Y x y W h (γ s) 1 + h / 2) / h -
        (AmbrosioSlide_Y x y W h (γ t) 1 + h / 2) / h| ≤ d := by
      rw [← sub_div, show AmbrosioSlide_Y x y W h (γ s) 1 + h / 2 -
          (AmbrosioSlide_Y x y W h (γ t) 1 + h / 2) = (γ s - γ t) 1 by rw [← hcomp 1]; ring,
        abs_div, abs_of_pos hh, div_le_iff₀ hh]
      have := abs_apply_le_norm (γ s - γ t) 1
      have : 0 ≤ 1 / a * ‖γ s - γ t‖ * h := by positivity
      have e : M * ‖γ s - γ t‖ * h = ‖γ s - γ t‖ + 1 / a * ‖γ s - γ t‖ * h := by
        rw [hM]; field_simp; ring
      rw [hdd, e]; linarith
    have hdm : d ≤ m / 2 := by
      have := mul_le_mul_of_nonneg_left hsm.le hM0.le
      have := mul_le_mul_of_nonneg_left hd hM0.le
      linarith
    have hd1 : d < 1 - 2 * C := by
      have := min_le_left (1 - 2 * C) (W / a - 2 * C); linarith
    have hd2 : d < W / a - 2 * C := by
      have := min_le_right (1 - 2 * C) (W / a - 2 * C); linarith
    obtain ⟨k, hk⟩ := AmbrosioSlide_sp_close (hlev s hs).symm (hlev t ht).symm hdU hdV hd1 hd2
    have eS : AmbrosioSlide_Xi x y W h a (γ s) = AmbrosioSlide_sp (W / a) C
        ((AmbrosioSlide_Y x y W h (γ s) 0 + W / 2) / a)
        ((AmbrosioSlide_Y x y W h (γ s) 1 + h / 2) / h) := by
      simp only [AmbrosioSlide_Xi, AmbrosioSlide_XiY, hlev s hs]
    have eT : AmbrosioSlide_Xi x y W h a (γ t) = AmbrosioSlide_sp (W / a) C
        ((AmbrosioSlide_Y x y W h (γ t) 0 + W / 2) / a)
        ((AmbrosioSlide_Y x y W h (γ t) 1 + h / 2) / h) := by
      simp only [AmbrosioSlide_Xi, AmbrosioSlide_XiY, hlev t ht]
    set Ξs := AmbrosioSlide_sp (W / a) C ((AmbrosioSlide_Y x y W h (γ s) 0 + W / 2) / a)
        ((AmbrosioSlide_Y x y W h (γ s) 1 + h / 2) / h) with hΞs
    set Ξt := AmbrosioSlide_sp (W / a) C ((AmbrosioSlide_Y x y W h (γ t) 0 + W / 2) / a)
        ((AmbrosioSlide_Y x y W h (γ t) 1 + h / 2) / h) with hΞt
    simp only [AmbrosioSlide_E, eS, eT]
    rw [← hκdef, ← AmbrosioSlide_expI_period Ξt κ P hκP k]
    refine (AmbrosioSlide_expI_lip _ _).trans ?_
    rw [show κ * Ξs - κ * (Ξt + k * P) = κ * (Ξs - Ξt - k * P) by ring, abs_mul, abs_of_pos hκ]
    have h3 : κ * (2 * d) ≤ 2 * κ * M * Lsp * |s - t| := by
      have := mul_le_mul_of_nonneg_left hd hM0.le
      rw [hdd]; nlinarith
    calc κ * |_| ≤ κ * (2 * d) := mul_le_mul_of_nonneg_left hk hκ.le
      _ ≤ 2 * κ * M * Lsp * |s - t| := h3
      _ ≤ K * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hst' : Δ ≤ |s - t| := not_lt.1 hst
    calc ‖AmbrosioSlide_E x y W h a P (γ s) - AmbrosioSlide_E x y W h a P (γ t)‖
        ≤ ‖AmbrosioSlide_E x y W h a P (γ s)‖ + ‖AmbrosioSlide_E x y W h a P (γ t)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [AmbrosioSlide_norm_E, AmbrosioSlide_norm_E]; norm_num
      _ ≤ 2 / Δ * |s - t| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΔ0]; nlinarith
      _ ≤ K * |s - t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end TwoThirds
