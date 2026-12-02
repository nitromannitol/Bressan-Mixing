import Bressan.DoubleLog.Basic

/-! # Intermediate statements of the proof of Proposition 3

This file states, as propositions, three steps of the proof of Proposition 3 of the paper, so that
they can be proved separately.

* `LocalDecomposition` is Proposition 8 (the local decomposition), in the form used here: the
  conclusion is stated on the disk `B_{r/8}(y₀)`, which lies in the paper's square `Q`, and the
  `L¹` bound of the remainder is `C r (ν + r (ν α₀)^{1/2})`, which follows from the `L²` isometry of
  `T` instead of the weak type (1,1) bound. The constants `126` and `2600` are the paper's; the
  constants of the remainder are not optimized.
* `FrozenFlow` says that a smooth periodic divergence-free field, frozen in time, moves an
  area-preserving map of the torus through area-preserving maps.
* `EnergyGrowth` is Step 3 of Section 6 on one time interval: when the particles move by the flow
  `X` and the disks move by a frozen field `w`, the energy of moving disks grows at most by the
  integral of `(1/δ) ‖b(t) − w‖_{L¹}` plus the average over the disks of a bound `S` on the
  deformation term `((w(z) − w(p))·(p − z)) / |p − z|²` of the paper, equation (19).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The Frobenius inner product `⟨A, B⟩` of two linear maps of the plane. -/
def frobInner (A B : Plane →L[ℝ] Plane) : ℝ :=
  ∑ i : Fin 2, inner ℝ (A (EuclideanSpace.single i 1)) (B (EuclideanSpace.single i 1))

/-- The part `A − max(⟨A, U⟩, 0) U` of a matrix `A` that is not a nonnegative multiple of `U`:
the function `E` of Proposition 8 and Section 6. -/
def offPart (U A : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  A - max (frobInner A U) 0 • U

/-- Proposition 8 of the paper, on the disk `B_{r/8}(y₀)`. Let `v` be a smooth divergence-free
field, `U` a traceless matrix with `|U| = 1`, and let `m`, `ν`, `α₀`, `α₁` bound
`∫_{B_{2r}} |Dv|`, `∫_{B_{2r}} |E|`, `sup_{B_{2r}} |Dv|` and `sup_{B_{2r}} |D²v|`, where
`E = Dv − max(⟨Dv, U⟩, 0) U`. Then on `B_{r/8}(y₀)` the field `v` is the sum of a shear
`g((x − y₀)·n) e`, a divergence-free field with gradient at most `2600 m / r²`, and a
divergence-free remainder, small in `L¹` and in `L∞`. -/
def LocalDecomposition : Prop :=
  ∀ (r : ℝ) (y₀ : Plane) (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (m ν α₀ α₁ : ℝ),
    0 < r → ContDiff ℝ ∞ v → (∀ x, divergence v x = 0) →
    LinearMap.trace ℝ Plane U.toLinearMap = 0 → gradientSize U = 1 →
    ∫ x in Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ m →
    ∫ x in Metric.ball y₀ (2 * r), gradientSize (offPart U (fderiv ℝ v x)) ≤ ν →
    (∀ x ∈ Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ α₀) →
    (∀ x ∈ Metric.ball y₀ (2 * r), ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ α₁) →
    ∃ (e n : Plane) (g : ℝ → ℝ) (vbd verr : Plane → Plane),
      ‖e‖ = 1 ∧ ‖n‖ = 1 ∧ inner ℝ e n = 0 ∧
      ContDiffOn ℝ ∞ g (Ioo (-(r / 8)) (r / 8)) ∧
      ContDiffOn ℝ ∞ vbd (Metric.ball y₀ (r / 8)) ∧
      ContDiffOn ℝ ∞ verr (Metric.ball y₀ (r / 8)) ∧
      (∀ x ∈ Metric.ball y₀ (r / 8), v x = g (inner ℝ (x - y₀) n) • e + vbd x + verr x) ∧
      ∫⁻ x in Metric.ball y₀ (r / 8), ENNReal.ofReal |deriv g (inner ℝ (x - y₀) n)| ≤
        ENNReal.ofReal (126 * m) ∧
      (∀ x ∈ Metric.ball y₀ (r / 8), divergence vbd x = 0) ∧
      (∀ x ∈ Metric.ball y₀ (r / 8), gradientSize (fderiv ℝ vbd x) ≤ 2600 * m / r ^ 2) ∧
      (∀ x ∈ Metric.ball y₀ (r / 8), divergence verr x = 0) ∧
      ∫⁻ x in Metric.ball y₀ (r / 8), ‖verr x‖ₑ ≤
        ENNReal.ofReal (1000 * r * (ν + r * Real.sqrt (ν * α₀))) ∧
      ∀ x ∈ Metric.ball y₀ (r / 8),
        ‖verr x‖ ≤ 1000 * r * (α₀ / r + α₁) ^ (2/3 : ℝ) * ν ^ (1/3 : ℝ)

/-- The flow of a smooth periodic divergence-free field `w`, frozen in time, on a time interval
`[t₀, t₁]` of length at most one, started from an area-preserving map `Φ₀`: a family of
area-preserving maps `Ψ t` with `Ψ t₀ = Φ₀`, continuous in `t` on `[t₀, t₁]`, and with
`∂ₜ Ψ t y = w (Ψ t y)` for `t₀ < t < t₁`. These are the hypotheses of `EnergyGrowth`. -/
def FrozenFlow : Prop :=
  ∀ (w : Plane → Plane), ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    (∀ p, divergence w p = 0) → ∀ (Φ₀ : AreaMap) (t₀ t₁ : ℝ), t₀ ≤ t₁ → t₁ ≤ t₀ + 1 →
      ∃ Ψ : ℝ → AreaMap, (Ψ t₀ : Plane → Plane) = Φ₀ ∧
        (∀ y, ContinuousOn (fun s => Ψ s y) (Icc t₀ t₁)) ∧
        ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t

/-- Step 3 of Section 6 of the paper, on one time interval `[t₀, t₁] ⊆ [0, 1]`. The particles
move by the flow `X` and the disks by maps `Ψ t` that follow a continuous periodic field `w`. Let
`S t z c` be a measurable periodic bound on the deformation term
`((w(z) − w(p))·(p − z)) / |p − z|²` at every point `z` of the moving disk `Ψ t (B_ρ(c))` and every
closest point `p` outside it, at distance between `δ` and `ρ`. Then the energy grows at most by the
integral over `[t₀, t₁]` of `(1/δ) ‖b(t) − w‖_{L¹}` plus `(πρ²)⁻¹ ∫_c ∫_{Ψ t (B_ρ(c))} S t z c`. -/
def EnergyGrowth : Prop :=
  ∀ (X : IncompressibleFlow) (ρ δ t₀ t₁ : ℝ) (Ψ : ℝ → AreaMap) (w : Plane → Plane)
    (S : ℝ → Plane → Plane → ℝ≥0∞),
    0 < δ → δ < ρ → ρ ≤ 1/8 → 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 →
    Continuous w → (∀ p k, w (p + lattice k) = w p) →
    (∀ y, ContinuousOn (fun s => Ψ s y) (Icc t₀ t₁)) →
    (∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t) →
    Measurable (fun q : ℝ × Plane × Plane => S q.1 q.2.1 q.2.2) →
    (∀ t z c k, S t (z + lattice k) c = S t z c) →
    (∀ t ∈ Ioo t₀ t₁, ∀ c z p, p ∉ Ψ t '' periodicBall c ρ → δ < dist z p → dist z p ≤ ρ →
        dist z p = Metric.infDist z (Ψ t '' periodicBall c ρ)ᶜ →
        ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤ S t z c) →
    energy ρ δ (X.trajectory t₁) (Ψ t₁) ≤ energy ρ δ (X.trajectory t₀) (Ψ t₀) +
      ∫⁻ t in Ioo t₀ t₁,
        (ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ +
          ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
            ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Ψ t '' periodicBall c ρ), S t z c)

end Bressan.DoubleLog
