import Bressan.Statement

/-! # Flows of velocity fields on the plane

The separation theorem uses the flow of a smooth velocity field on the plane that is bounded and
Lipschitz in space for `0 ≤ t ≤ 1`: a periodic field, or a field with compact support. Such a field
has a flow on `[0,1]` (the Picard–Lindelöf theorem), its solution curves are unique, its maps are
continuous (Grönwall's inequality), and if the field is divergence-free then each map preserves
area (Liouville's theorem). -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal
namespace Bressan.Separation

/-- A smooth velocity field on the plane that is bounded, and Lipschitz in space with one constant,
for `0 ≤ t ≤ 1`. -/
structure BoundedLipschitz (f : ℝ → Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry f)
  bounded : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖f t p‖ ≤ M
  lipschitz : ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (f t)

/-- `Ψ` is a flow of `f` on `[0,1]`: its trajectories start at the identity and solve
`∂ₜ Ψ_t(p) = f(t, Ψ_t(p))` for `0 ≤ t ≤ 1`. -/
def IsFlow (f Ψ : ℝ → Plane → Plane) : Prop :=
  (∀ p, Ψ 0 p = p) ∧
    ∀ p, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Ψ s p) (f t (Ψ t p)) (Icc 0 1) t

/-- Existence of the flow (Picard–Lindelöf). -/
theorem flow_exists {f : ℝ → Plane → Plane} (hf : BoundedLipschitz f) :
    ∃ Ψ, IsFlow f Ψ := by
  sorry

/-- Uniqueness of solution curves on `[0,1]`. -/
theorem curve_unique {f : ℝ → Plane → Plane} (hf : BoundedLipschitz f) {γ δ : ℝ → Plane}
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (f t (γ t)) (Icc 0 1) t)
    (hδ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt δ (f t (δ t)) (Icc 0 1) t) (h0 : γ 0 = δ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, γ t = δ t := by
  sorry

/-- The maps of the flow are continuous (Grönwall). -/
theorem flow_continuous {f Ψ : ℝ → Plane → Plane} (hf : BoundedLipschitz f) (hΨ : IsFlow f Ψ) :
    ∀ t ∈ Icc (0:ℝ) 1, Continuous (Ψ t) := by
  sorry

/-- The maps of the flow of a divergence-free field preserve area (Liouville). -/
theorem flow_area {f Ψ : ℝ → Plane → Plane} (hf : BoundedLipschitz f)
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (f t) p = 0) (hΨ : IsFlow f Ψ) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ Ω : Set Plane, MeasurableSet Ω → volume (Ψ t '' Ω) = volume Ω := by
  sorry

/-- A trajectory moves by at most the bound on the speed times the elapsed time. -/
theorem displacement_le {f Ψ : ℝ → Plane → Plane} (hΨ : IsFlow f Ψ) {V : ℝ}
    (hV : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖f t p‖ ≤ V) :
    ∀ p, ∀ t ∈ Icc (0:ℝ) 1, ‖Ψ t p - p‖ ≤ V * t := by
  sorry

/-- A smooth field that vanishes off a box is bounded and Lipschitz. -/
theorem boundedLipschitz_of_support {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {R : ℝ} (hR : ∀ t p, p ∉ box R → f t p = 0) :
    BoundedLipschitz f := by
  sorry

/-- A smooth `ℤ²`-periodic field is bounded and Lipschitz. -/
theorem boundedLipschitz_of_periodic {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hper : ∀ t p k, f t (p + lattice k) = f t p) :
    BoundedLipschitz f := by
  sorry

end Bressan.Separation
