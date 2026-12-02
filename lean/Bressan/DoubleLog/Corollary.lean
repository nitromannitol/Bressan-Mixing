import Bressan.DoubleLog.Basic
import Bressan.Action

/-! # Corollary 2 from Theorem 1

The proof of Corollary 2 in the paper: if `ε < 1/16`, the field `(s, z) ↦ τ b(sτ, z)` on
`[0,1] × 𝕋²` is smooth and divergence-free, its flow at time `s` is `X_{sτ}`, and its cost is
`∫₀^τ ‖D_x b(t,·)‖_{L¹} dt ≤ C τ`; the first inequality of Theorem 1 then gives
`log log (1/ε) ≤ 2.6·10¹⁰ (C τ + 1)`. The construction of the rescaled flow follows
`Bressan.Speed.time_change` in `SpeedTimeChange.lean`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Bressan.DoubleLog

/-- The flow `s ↦ X_{sτ}` on `[0,1]`, of velocity `τ b(sτ, ·)`. -/
def IncompressibleFlowOn.rescale {τ : ℝ} (hτ : 0 < τ) (X : IncompressibleFlowOn τ) :
    IncompressibleFlow where
  velocity := fun s p => τ • X.velocity (τ * s) p
  trajectory := fun s p => X.trajectory (τ * s) p
  smoothVelocity := by
    have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => τ • X.velocity (τ * q.1) q.2) :=
      (contDiff_const (c := τ)).smul (X.smoothVelocity.comp
        ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    exact h
  smoothTrajectory := X.smoothTrajectory.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  periodic := fun t p k => by
    show τ • X.velocity (τ * t) (p + lattice k) = τ • X.velocity (τ * t) p
    rw [X.periodic]
  equivariant := fun t p k => X.equivariant _ _ _
  initial := by
    funext p
    show X.trajectory (τ * 0) p = id p
    rw [mul_zero, X.initial]
  solves := fun s hs p => by
    have hmem : τ * s ∈ Icc (0 : ℝ) τ :=
      ⟨mul_nonneg hτ.le hs.1, by nlinarith [hs.2]⟩
    have h := (X.solves (τ * s) hmem p).scomp s ((hasDerivAt_id s).const_mul τ)
    rw [mul_one] at h
    exact h
  jacobian := fun s hs p => X.jacobian _ ⟨mul_nonneg hτ.le hs.1, by nlinarith [hs.2]⟩ p
  preservesArea := fun s hs =>
    X.preservesArea _ ⟨mul_nonneg hτ.le hs.1, by nlinarith [hs.2]⟩

/-- The cost of the rescaled flow is at most `C τ`. -/
theorem IncompressibleFlowOn.cost_rescale_le {τ : ℝ} (hτ : 0 < τ) (X : IncompressibleFlowOn τ)
    {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) τ, ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p) ≤ C) :
    cost (X.rescale hτ) ≤ C * τ := by
  set Y := X.rescale hτ
  have hcont := Concatenation.density_continuous Y
  have spatial (s : ℝ) : Differentiable ℝ (X.velocity s) :=
    (X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun p : Plane => (s, p)))).differentiable (by simp)
  have dens (s : ℝ) : Concatenation.density Y s =
      τ * ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity (τ * s)) p) := by
    have hh (p : Plane) : fderiv ℝ (fun q => τ • X.velocity (τ * s) q) p =
        τ • fderiv ℝ (X.velocity (τ * s)) p :=
      ((spatial (τ * s) p).hasFDerivAt.const_smul τ).fderiv
    change (∫ p in unitCell, gradientSize (fderiv ℝ (fun q => τ • X.velocity (τ * s) q) p)) = _
    simp_rw [hh, Concatenation.gradientSize_smul, abs_of_pos hτ]
    rw [integral_const_mul]
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, Concatenation.density Y s ≤ C * τ := by
    intro s hs
    rw [dens, mul_comm C τ]
    exact mul_le_mul_of_nonneg_left
      (hC _ ⟨mul_nonneg hτ.le hs.1, by nlinarith [hs.2]⟩) hτ.le
  change ∫ t in (0 : ℝ)..1, Concatenation.density Y t ≤ C * τ
  calc ∫ t in (0 : ℝ)..1, Concatenation.density Y t ≤ ∫ t in (0 : ℝ)..1, C * τ :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
          intervalIntegrable_const hle
    _ = C * τ := by simp

/-- Corollary 2 of the paper, from Theorem 1. -/
theorem scaleBound_of (h : DoubleLogBound) : ScaleBound := by
  intro τ hτ C hC0 X hC ε hε hmix
  have hx : 0 < 2.6e10 * (C * τ + 1) := by positivity
  rcases lt_or_ge ε (1/16) with hε' | hε'
  · set Y := X.rescale hτ
    have hY : mixed (finalColor Y) (1/4) ε := by
      change mixed ((fun p => X.trajectory (τ * 1) p) '' halfBand) (1/4) ε
      simpa using hmix
    have h1 := (h ε hε hε' Y hY).1
    have hcost := X.cost_rescale_le hτ hC
    have hL : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    have hll : Real.log (Real.log (1 / ε)) ≤ 2.6e10 * (C * τ + 1) := by
      have := h1.trans hcost
      rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)] at this
      linarith
    have hlog : Real.log (1 / ε) ≤ Real.exp (2.6e10 * (C * τ + 1)) := by
      rw [← Real.exp_log hL]
      exact Real.exp_le_exp.mpr hll
    have : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    rw [this] at hlog
    rw [← Real.exp_log hε]
    exact Real.exp_le_exp.mpr (by linarith)
  · have h3 : 3 ≤ Real.exp (2.6e10 * (C * τ + 1)) := by
      have := Real.add_one_le_exp (2.6e10 * (C * τ + 1))
      nlinarith
    have he : Real.exp (-Real.exp (2.6e10 * (C * τ + 1))) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3' : Real.exp (-3) < 1/16 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
      have he1 := Real.exp_one_gt_d9
      have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at h2 ⊢
      linarith
    linarith

end Bressan.DoubleLog
