import Bressan.PlaneODEVariation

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
open Bressan.PlaneODE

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
  obtain ⟨hs, ⟨M, hM⟩, ⟨K, hK⟩⟩ := hf
  choose α h0 hα using
    exists_solution (fun x => (continuous_time hs x).continuousOn) hM hK
  exact ⟨fun s p => α p s, h0, fun p t ht => hα p t ht⟩

/-- Uniqueness of solution curves on `[0,1]`. -/
theorem curve_unique {f : ℝ → Plane → Plane} (hf : BoundedLipschitz f) {γ δ : ℝ → Plane}
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (f t (γ t)) (Icc 0 1) t)
    (hδ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt δ (f t (δ t)) (Icc 0 1) t) (h0 : γ 0 = δ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, γ t = δ t := by
  obtain ⟨K, hK⟩ := hf.lipschitz
  intro t ht
  have := dist_le_of_solutions hK hγ hδ t ht
  rw [h0, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

/-- The maps of the flow are continuous (Grönwall). -/
theorem flow_continuous {f Ψ : ℝ → Plane → Plane} (hf : BoundedLipschitz f) (hΨ : IsFlow f Ψ) :
    ∀ t ∈ Icc (0:ℝ) 1, Continuous (Ψ t) := by
  obtain ⟨K, hK⟩ := hf.lipschitz
  intro t ht
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp K, (Real.exp_pos _).le⟩)
    fun p q => ?_).continuous
  have := dist_le_of_solutions hK (hΨ.2 p) (hΨ.2 q) t ht
  rw [hΨ.1, hΨ.1] at this
  calc dist (Ψ t p) (Ψ t q) ≤ dist p q * Real.exp (K * t) := this
    _ ≤ dist p q * Real.exp K := by
        gcongr
        nlinarith [ht.2, K.2]
    _ = _ := mul_comm _ _

/-- The maps of the flow of a divergence-free field preserve area (Liouville). -/
theorem flow_area {f Ψ : ℝ → Plane → Plane} (hf : BoundedLipschitz f)
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (f t) p = 0) (hΨ : IsFlow f Ψ) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ Ω : Set Plane, MeasurableSet Ω → volume (Ψ t '' Ω) = volume Ω := by
  obtain ⟨K, hK⟩ := hf.lipschitz
  exact flow_volume_image hf.smooth hK hdiv hΨ.1 hΨ.2

/-- A trajectory moves by at most the bound on the speed times the elapsed time. -/
theorem displacement_le {f Ψ : ℝ → Plane → Plane} (hΨ : IsFlow f Ψ) {V : ℝ}
    (hV : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖f t p‖ ≤ V) :
    ∀ p, ∀ t ∈ Icc (0:ℝ) 1, ‖Ψ t p - p‖ ≤ V * t := by
  intro p t ht
  have := norm_image_sub_le_of_norm_deriv_le_segment' (hΨ.2 p)
    (fun s hs => hV s (Ico_subset_Icc_self hs) _) t ht
  simpa [hΨ.1] using this

/-- A smooth field that vanishes off a box is bounded and Lipschitz. -/
theorem boundedLipschitz_of_support {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {R : ℝ} (hR : ∀ t p, p ∉ box R → f t p = 0) :
    BoundedLipschitz f := by
  have h := bounded_lipschitz_of_compact hf (isCompact_box R) fun t p => by
    by_cases hp : p ∈ box R
    · exact Or.inr ⟨p, hp, rfl, rfl⟩
    · refine Or.inl ⟨hR t p hp, ?_⟩
      have hev : f t =ᶠ[nhds p] fun _ => 0 :=
        Filter.eventually_of_mem ((isCompact_box R).isClosed.isOpen_compl.mem_nhds hp)
          fun q hq => hR t q hq
      rw [hev.fderiv_eq]
      simp
  exact ⟨hf, h.1, h.2⟩

/-- A smooth `ℤ²`-periodic field is bounded and Lipschitz. -/
theorem boundedLipschitz_of_periodic {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hper : ∀ t p k, f t (p + lattice k) = f t p) :
    BoundedLipschitz f := by
  have h := bounded_lipschitz_of_compact hf (isCompact_box 1) fun t p => by
    let k : Fin 2 → ℤ := fun i => -⌊p i⌋
    have hk : ∀ i, (p + lattice k) i = Int.fract (p i) := fun i => by
      simp [k, lattice, ← Int.self_sub_floor, sub_eq_add_neg]
    refine Or.inr ⟨p + lattice k, ⟨?_, ?_⟩, (hper t p k).symm, ?_⟩
    · rw [hk, abs_le]
      exact ⟨by linarith [Int.fract_nonneg (p 0)], (Int.fract_lt_one _).le⟩
    · rw [hk, abs_le]
      exact ⟨by linarith [Int.fract_nonneg (p 1)], (Int.fract_lt_one _).le⟩
    · have : f t = fun x => f t (x + lattice k) := funext fun x => (hper t x k).symm
      conv_lhs => rw [this]
      exact fderiv_comp_add_right _
  exact ⟨hf, h.1, h.2⟩

end Bressan.Separation
