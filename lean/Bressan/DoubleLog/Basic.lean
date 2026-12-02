import Bressan.DoubleLogStatement

/-! # Definitions for the proof of the double logarithmic lower bound

The torus is represented, as in `Bressan.Statement`, by `ℤ²`-periodic objects on
`Plane = EuclideanSpace ℝ (Fin 2)`.

* `periodicBall c ρ` is the lift of the disk of radius `ρ` about the image of `c` on the torus.
* An `AreaMap` is an equivariant, continuous, bijective, measure-preserving map of the plane: the
  lift of an area-preserving homeomorphism of the torus.
* `gap X Φ ρ u c` is the distance from `X u` to the complement of `Φ(B_ρ(c))`, and `energy ρ δ X Φ`
  is the energy of moving disks `𝓔_{ρ,δ}(X, Φ)` of the paper, equation (1), as a lower integral.
* `toC`, `dbar`, `dz`, `cauchyKernel` and `conjCauchyKernel` are the complex coordinate, the Wirtinger
  derivatives `∂_{z̄}` and `∂_z`, and the kernels `1/(πz)` and `1/(π z̄)` of Section 4 of the paper.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-! ## Disks on the torus and area-preserving maps -/

/-- The lift to the plane of the open disk of radius `ρ` about the image of `c` on the torus. -/
def periodicBall (c : Plane) (ρ : ℝ) : Set Plane :=
  ⋃ k : Fin 2 → ℤ, Metric.ball (c + lattice k) ρ

/-- The lift to the plane of an area-preserving homeomorphism of the torus: an equivariant,
continuous, bijective map of the plane that preserves Lebesgue measure. -/
structure AreaMap where
  toFun : Plane → Plane
  continuous : Continuous toFun
  bijective : Function.Bijective toFun
  equivariant : ∀ p k, toFun (p + lattice k) = toFun p + lattice k
  preserving : MeasurePreserving toFun volume volume

instance : CoeFun AreaMap (fun _ => Plane → Plane) := ⟨AreaMap.toFun⟩

/-! ## The energy of moving disks -/

/-- `r(u, c)` of the paper: the distance from `X u` to the complement of the image under `Φ` of the
disk of radius `ρ` about `c` on the torus. -/
def gap (X Φ : Plane → Plane) (ρ : ℝ) (u c : Plane) : ℝ :=
  Metric.infDist (X u) (Φ '' periodicBall c ρ)ᶜ

/-- The energy of moving disks, equation (1) of the paper:
`(πρ²)⁻¹ ∫_{𝕋²} ∫_{B_ρ(c)} log (ρ / max(δ, r(u,c))) du dc`. -/
def energy (ρ δ : ℝ) (X Φ : Plane → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
    ∫⁻ c in unitCell, ∫⁻ u in Metric.ball c ρ,
      ENNReal.ofReal (Real.log (ρ / max δ (gap X Φ ρ u c)))

/-! ## The scales of Proposition 3 -/

/-- `N_j = 1000 ⌈16000 Λ⌉^j`, equation (3) of the paper. -/
def gridN (Λ : ℝ) (j : ℕ) : ℕ := 1000 * ⌈16000 * Λ⌉₊ ^ j

/-- `ρ_j = 1 / (2 N_j)`. -/
def scaleρ (Λ : ℝ) (j : ℕ) : ℝ := 1 / (2 * (gridN Λ j : ℝ))

/-- `δ_j = ρ_j / Λ`. -/
def scaleδ (Λ : ℝ) (j : ℕ) : ℝ := scaleρ Λ j / Λ

/-! ## Complex notation -/

/-- The point `x₁ + i x₂` of `ℂ` for a point `x` of the plane. -/
def toC (x : Plane) : ℂ := ⟨x 0, x 1⟩

/-- The first coordinate direction of the plane. -/
def e₁ : Plane := EuclideanSpace.single 0 1

/-- The second coordinate direction of the plane. -/
def e₂ : Plane := EuclideanSpace.single 1 1

/-- The Wirtinger derivative `∂_{z̄} g = (∂₁g + i ∂₂g)/2` of a complex function on the plane. -/
def dbar (g : Plane → ℂ) (x : Plane) : ℂ :=
  (fderiv ℝ g x e₁ + Complex.I * fderiv ℝ g x e₂) / 2

/-- The Wirtinger derivative `∂_z g = (∂₁g − i ∂₂g)/2` of a complex function on the plane. -/
def dz (g : Plane → ℂ) (x : Plane) : ℂ :=
  (fderiv ℝ g x e₁ - Complex.I * fderiv ℝ g x e₂) / 2

/-- The kernel `K̄(z) = 1/(πz)` of the paper, with `K̄ * ∂_{z̄} g = g`. -/
def cauchyKernel (x : Plane) : ℂ := 1 / (Real.pi * toC x)

/-- The kernel `K(z) = 1/(π z̄)` of the paper, with `K * ∂_z g = g`. -/
def conjCauchyKernel (x : Plane) : ℂ := 1 / (Real.pi * (starRingEnd ℂ) (toC x))

/-- The conjugate Beurling transform `T g = K * ∂_{z̄} g` of the paper, Section 4. -/
def beurling (g : Plane → ℂ) (z : Plane) : ℂ := ∫ ζ, conjCauchyKernel (z - ζ) * dbar g ζ

/-! ## The three propositions from which Theorem 1 follows

`DoubleLog.doubleLogBound_of` (in `Theorem.lean`) derives `DoubleLogBound` from them. -/

/-- The explicit constant of the error terms of Proposition 3, as proved here. The paper's error
terms are `2·10¹⁰ Λ M (1 + log (1 + √J)) / √J + 10¹⁵ Λ² M / J^{1/6}`; the proof here bounds the
`L¹` error of the approximation through the `L²` isometry of `T` instead of a weak type (1,1)
bound, and all its error terms are at most `errConst Λ² M / J^{1/6}`. -/
def errConst : ℝ := 10 ^ 40

/-- Proposition 3 of the paper, with the error terms bounded by `errConst Λ² M / J^{1/6}`, without
the hypothesis that the velocity has spatial mean zero, and with `3` in place of `2` (the energy
at time zero is bounded by `2` instead of `3/2`, which avoids an integral in polar coordinates;
Theorem 1 has room for this). -/
def BandEstimate : Prop :=
  ∀ (X : IncompressibleFlow) (M Λ : ℝ) (J : ℕ), cost X ≤ M → 0 < M → 1 < Λ → 1 ≤ J →
    ∃ j < J, ∃ Φ : AreaMap,
      energy (scaleρ Λ j) (scaleδ Λ j) (X.trajectory 1) Φ ≤
        ENNReal.ofReal (3 + 8e6 * M + errConst * Λ ^ 2 * M / (J : ℝ) ^ (1/6 : ℝ))

/-- Lemma 4 of the paper: mixing at scale `ε ≤ δ/2` forces the energy to be at least
`log (ρ/δ) / 260`. -/
def MixingLemma : Prop :=
  ∀ ε δ ρ : ℝ, 0 < ε → 2 * ε ≤ δ → δ < ρ → ρ ≤ 1/8 → ∀ X Φ : AreaMap,
    mixed (X '' halfBand) (1/4) ε → ENNReal.ofReal (Real.log (ρ / δ) / 260) ≤ energy ρ δ X Φ

/-- Step 3 of the proof of Theorem 1: mixing at a scale `ε < 1/16` costs at least `5·10⁻⁵`. -/
def UniformCost : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/16 → ∀ X : IncompressibleFlow, mixed (finalColor X) (1/4) ε →
    5e-5 ≤ cost X

end Bressan.DoubleLog
