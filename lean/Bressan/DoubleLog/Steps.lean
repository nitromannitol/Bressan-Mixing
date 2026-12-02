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
        ((ENNReal.ofReal (1 / δ) * ∫⁻ z in unitCell, ‖X.velocity t z - w z‖ₑ) +
          ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
            ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Ψ t '' periodicBall c ρ), S t z c)

/-! ## Steps 1 and 2 of Section 6 -/

/-- Step 1 of Section 6 and the alignment bound (9). Given a flow of cost at most `M`, there are a
scale index `j < J`, a smoothed velocity `b₁ t = b t * μ_{j+1}`, a measurable field of traceless unit
matrices `U t y` (the direction of `D b₁ * η_σ`) and a field `G` (`D b * μ_{j+2}`, or `D b` if
`j + 1 = J`) such that: `b₁ t` is smooth and periodic, and divergence-free for `t ∈ [0, 1]`;
`‖b t − b₁ t‖_{L¹} ≤ (δ/50) ‖D b t‖_{L¹}` and `‖D b₁ t‖_{L¹} ≤ ‖D b t‖_{L¹}`; the alignment defect
`∫₀¹ ∫_{𝕋²} ∫_{B_{80ρ}(y)} |D b₁ − max(⟨D b₁, U⟩, 0) U|` is at most `10⁶ ρ² M / √J`; and `D b₁`,
`D² b₁` are bounded by local `L¹` norms of `G` at the scale `σ' = σ_{j+1} = 160 ρ_{j+1}`, with
`‖G t‖_{L¹} ≤ ‖D b t‖_{L¹}`. Here `ρ = ρ_j`, `δ = δ_j`. -/
def SmoothingStep : Prop :=
  ∀ (X : IncompressibleFlow) (M Λ : ℝ) (J : ℕ), cost X ≤ M → 0 < M → 1 < Λ → 1 ≤ J →
    ∃ j < J, ∃ (b₁ : ℝ → Plane → Plane) (U G : ℝ → Plane → (Plane →L[ℝ] Plane)),
      (∀ t, ContDiff ℝ ∞ (b₁ t)) ∧ (∀ t p k, b₁ t (p + lattice k) = b₁ t p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, divergence (b₁ t) x = 0) ∧
      Continuous (fun q : ℝ × Plane => fderiv ℝ (b₁ q.1) q.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∫⁻ x in unitCell, ‖X.velocity t x - b₁ t x‖ₑ ≤
        ENNReal.ofReal (scaleδ Λ j / 50 *
          ∫ x in unitCell, gradientSize (fderiv ℝ (X.velocity t) x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∫ x in unitCell, gradientSize (fderiv ℝ (b₁ t) x) ≤
        ∫ x in unitCell, gradientSize (fderiv ℝ (X.velocity t) x)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
        LinearMap.trace ℝ Plane (U t y).toLinearMap = 0 ∧ gradientSize (U t y) = 1) ∧
      (∀ t y k, U t (y + lattice k) = U t y) ∧
      Measurable (fun q : ℝ × Plane => U q.1 q.2) ∧
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in unitCell, ∫⁻ z in Metric.ball y (80 * scaleρ Λ j),
          ENNReal.ofReal (gradientSize (offPart (U t y) (fderiv ℝ (b₁ t) z))) ≤
        ENNReal.ofReal (10 ^ 6 * scaleρ Λ j ^ 2 * M / Real.sqrt J) ∧
      Continuous (fun q : ℝ × Plane => G q.1 q.2) ∧ (∀ t z k, G t (z + lattice k) = G t z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∫ z in unitCell, gradientSize (G t z) ≤
        ∫ z in unitCell, gradientSize (fderiv ℝ (X.velocity t) z)) ∧
      (∀ t z, gradientSize (fderiv ℝ (b₁ t) z) ≤
        10 / (160 * scaleρ Λ (j + 1)) ^ 2 *
          ∫ y in Metric.ball z (320 * scaleρ Λ (j + 1)), gradientSize (G t y)) ∧
      ∀ t z, ‖fderiv ℝ (fderiv ℝ (b₁ t)) z‖ ≤
        10 / (160 * scaleρ Λ (j + 1)) ^ 3 *
          ∫ y in Metric.ball z (320 * scaleρ Λ (j + 1)), gradientSize (G t y)

/-- The grid point `y_ℓ = ξ + 2ρ ℓ` of Step 2 of Section 6, for `ℓ ∈ {0, …, N − 1}²`. -/
def gridPt (ξ : Plane) (ρ : ℝ) {N : ℕ} (ℓ : Fin N × Fin N) : Plane :=
  ξ + (2 * ρ) • lattice ![((ℓ.1 : ℕ) : ℤ), ((ℓ.2 : ℕ) : ℤ)]

/-- Step 2 of Section 6 at one time: the frozen field `w_k`. Let `v` be a smooth periodic
divergence-free field, `ρ = 1/(2N)`, and at each grid point `y_ℓ` let `U ℓ`, `m ℓ`, `ν ℓ`,
`α₀ ℓ`, `α₁ ℓ` satisfy the hypotheses of Proposition 8 at radius `40ρ`. Then there is a smooth
periodic divergence-free field `w` with `‖v − w‖_{L¹}` bounded by the remainders, and a bound
`Sh d z` on the deformation term `((w(z) − w(p))·(p − z)) / |p − z|²` at every point `z` at distance
`r ∈ (0, ρ]` from a closed set `C` with closest point `p`, which depends on `C` only through its
distance function `d`; `Sh` is measurable in parameters, periodic, and its average over the
moving disks `Φ(B_ρ(c))` is at most `Σ_ℓ (1393 m_ℓ + 10¹⁰ ρ² (α₀/ρ + α₁)^{2/3} ν^{1/3})`: the
shears (Lemma 9), the bounded parts and the gluing terms of the paper. -/
def FrozenFieldStep : Prop :=
  ∀ (v : Plane → Plane) (N : ℕ) (ρ : ℝ) (ξ : Plane) (U : Fin N × Fin N → (Plane →L[ℝ] Plane))
    (m ν α₀ α₁ : Fin N × Fin N → ℝ),
    1000 ≤ N → 2 * ρ * N = 1 →
    ContDiff ℝ ∞ v → (∀ p k, v (p + lattice k) = v p) → (∀ x, divergence v x = 0) →
    (∀ ℓ, LinearMap.trace ℝ Plane (U ℓ).toLinearMap = 0 ∧ gradientSize (U ℓ) = 1) →
    (∀ ℓ, ∫ x in Metric.ball (gridPt ξ ρ ℓ) (80 * ρ), gradientSize (fderiv ℝ v x) ≤ m ℓ) →
    (∀ ℓ, ∫ x in Metric.ball (gridPt ξ ρ ℓ) (80 * ρ),
      gradientSize (offPart (U ℓ) (fderiv ℝ v x)) ≤ ν ℓ) →
    (∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ), gradientSize (fderiv ℝ v x) ≤ α₀ ℓ) →
    (∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ), ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ α₁ ℓ) →
    ∃ (w : Plane → Plane) (Sh : (Plane → ℝ) → Plane → ℝ≥0∞),
      ContDiff ℝ ∞ w ∧ (∀ p k, w (p + lattice k) = w p) ∧ (∀ x, divergence w x = 0) ∧
      ∫⁻ x in unitCell, ‖v x - w x‖ₑ ≤
        ENNReal.ofReal (10 ^ 8 * ρ * ∑ ℓ, (ν ℓ + ρ * Real.sqrt (ν ℓ * α₀ ℓ))) ∧
      (∀ (C : Set Plane) (z p : Plane), p ∈ C → 0 < dist z p → dist z p ≤ ρ →
        dist z p = Metric.infDist z C →
        ENNReal.ofReal (inner ℝ (p - z) (w z - w p) / dist z p ^ 2) ≤
          Sh (fun x => Metric.infDist x C) z) ∧
      (∀ D : ℝ → Plane → Plane → ℝ,
        Measurable (fun q : ℝ × Plane × Plane => D q.1 q.2.1 q.2.2) →
        Measurable (fun q : ℝ × Plane × Plane => Sh (fun x => D q.1 x q.2.2) q.2.1)) ∧
      (∀ d : Plane → ℝ, (∀ x k, d (x + lattice k) = d x) →
        ∀ z k, Sh d (z + lattice k) = Sh d z) ∧
      ∀ Φ : AreaMap,
        ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
            ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Φ '' periodicBall c ρ),
              Sh (fun x => Metric.infDist x (Φ '' periodicBall c ρ)ᶜ) z ≤
          ENNReal.ofReal (∑ ℓ, (1393 * m ℓ +
            10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2/3 : ℝ) * ν ℓ ^ (1/3 : ℝ)))

end Bressan.DoubleLog
