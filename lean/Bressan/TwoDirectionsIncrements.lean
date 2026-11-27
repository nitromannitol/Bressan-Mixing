import Bressan.TwoDirectionsIncrementsDefs
import Bressan.OneSidedMaximal
import Bressan.LipschitzArea

/-! # The estimate for two increments on the plane -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Bressan.TwoDirections

/-- The sets in (2) are Borel for continuous profiles in each of the four orientations. -/
theorem measurableSet_incrementSet {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (k : ℝ) (uForward vForward : Bool) : MeasurableSet (incrementSet a b k uForward vForward) := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | Real.exp q.2.2 ≤
      k * oneSidedIncrement (fun u => a (u, q.1.2)) q.1.1 (Real.exp q.2.1) uForward ∧
    Real.exp q.2.1 ≤ k * oneSidedIncrement (fun v => b (q.1.1, v)) q.1.2 (Real.exp q.2.2) vForward}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp q.2.2)
          (g := fun q => k * oneSidedIncrement (fun u => a (u, q.1.2)) q.1.1
            (Real.exp q.2.1) uForward)
      · fun_prop
      · cases uForward <;> dsimp [oneSidedIncrement] <;> fun_prop
    · apply isClosed_le (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp q.2.1)
          (g := fun q => k * oneSidedIncrement (fun v => b (q.1.1, v)) q.1.2
            (Real.exp q.2.2) vForward)
      · fun_prop
      · cases vForward <;> dsimp [oneSidedIncrement] <;> fun_prop
  have eq : incrementSet a b k uForward vForward = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨ℓ, hℓ, h, hh, hu, hv⟩
      refine ⟨(p, Real.log ℓ, Real.log h), ?_, rfl⟩
      simpa only [S, mem_setOf_eq, Real.exp_log hℓ, Real.exp_log hh] using And.intro hu hv
    · rintro ⟨⟨z, s, t⟩, h, rfl⟩
      exact ⟨_, Real.exp_pos s, _, Real.exp_pos t, h⟩
  rw [eq]
  obtain ⟨K, hK, hEq⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hS (subset_univ _)).image continuous_fst
  rw [← hEq]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

private lemma hasDerivAt_horizontal {a : ℝ × ℝ → ℝ} {x v : ℝ} (h : DifferentiableAt ℝ a (x,v)) :
    HasDerivAt (fun t => a (t,v)) (partialU a (x,v)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v))

/-- A Lipschitz function whose first partial derivative is nonnegative almost everywhere is
nondecreasing on each horizontal line. -/
theorem monotone_horizontal_of_ae_partialU_nonneg {a : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (ha : LipschitzWith C a) (h : ∀ᵐ p, 0 ≤ partialU a p) (v : ℝ) :
    Monotone fun u => a (u, v) := by
  have hgrad := h.and (ha.ae_differentiableAt (μ := volume))
  have hver := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgrad)
  intro x y hxy
  have hclosed : IsClosed {w : ℝ | a (x,w) ≤ a (y,w)} := isClosed_le
    (ha.continuous.comp (continuous_const.prodMk continuous_id))
    (ha.continuous.comp (continuous_const.prodMk continuous_id))
  have hall : ∀ᵐ w, a (x,w) ≤ a (y,w) := by
    filter_upwards [hver] with w hw
    have hs : LipschitzWith C (fun u => a (u,w)) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro p q
      simpa [Prod.dist_eq] using ha.dist_le_mul (p,w) (q,w)
    have hd : 0 ≤ᵐ[volume] deriv (fun u => a (u,w)) := hw.mono fun u hu => by
      rw [(hasDerivAt_horizontal hu.2).deriv]
      exact hu.1
    have hdiff := hs.lipschitzOnWith.absolutelyContinuousOnInterval
      (a := x) (b := y) |>.integral_deriv_eq_sub
    exact sub_nonneg.mp (hdiff ▸ intervalIntegral.integral_nonneg_of_ae hxy hd)
  have hdense := Measure.dense_of_ae hall
  have hl : closure {w : ℝ | a (x,w) ≤ a (y,w)} = univ := hdense.closure_eq
  have hmem : v ∈ closure {w : ℝ | a (x,w) ≤ a (y,w)} := by rw [hl]; trivial
  rw [hclosed.closure_eq] at hmem
  exact hmem

/-- The map `(u,v) ↦ (u - K b(u,v),v)` is bi-Lipschitz. Its inverse increases in the
second coordinate along each vertical line, and its preimage does not increase area. -/
theorem exists_increment_homeomorph {b : ℝ × ℝ → ℝ} {C : ℝ≥0}
    (hb : LipschitzWith C b) (hbdd : Bornology.IsBounded (range b))
    (hu : ∀ v, Antitone fun u => b (u, v)) (hv : ∀ u, Monotone fun v => b (u, v))
    {K : ℝ} (hK : 0 < K) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ p, e p = (p.1 - K * b p, p.2)) ∧
      (∃ C₁ : ℝ≥0, LipschitzWith C₁ e) ∧ (∃ C₂ : ℝ≥0, LipschitzWith C₂ e.symm) ∧
      (∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) ∧
      ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s := by
  sorry

/-- Formula (3) for the change of coordinates `w = u - K b(u,v)`. -/
theorem integral_partialV_comp_symm {a b : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ≥0}
    (ha : LipschitzWith C₁ a) (hb : LipschitzWith C₂ b) {K : ℝ} (hK : 0 < K)
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - K * b p, p.2))
    {C₃ : ℝ≥0} (he' : LipschitzWith C₃ e.symm) (hsign : ∀ᵐ p, partialU b p ≤ 0)
    (hT : Integrable (partialV a)) (hJ : Integrable (jacobianDensity a b)) :
    Integrable (partialV (a ∘ e.symm)) ∧
    (∫ p, partialV (a ∘ e.symm) p) = (∫ p, partialV a p) + K * ∫ p, jacobianDensity a b p := by
  sorry

/-- A forward witness in (2), with the two lengths specified. -/
def ForwardWitness (a b : ℝ × ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (ℓ h : ℝ) : Prop :=
  0 < ℓ ∧ 0 < h ∧ h ≤ k * (a (p.1 + ℓ, p.2) - a p) ∧
    ℓ ≤ k * (b (p.1, p.2 + h) - b p)

/-- The first case of (2), where the inverse coordinate reaches the far endpoint, is bounded
by the forward maximal inequality in `v`. -/
theorem volume_increment_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hau : ∀ v, Monotone fun u => a (u, v)) (hav : ∀ u, Monotone fun v => a (u, v))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1)
    (hvol : ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (e ⁻¹' s) ≤ volume s)
    {C : ℝ≥0} (hcomp : LipschitzWith C (a ∘ e.symm)) (hint : Integrable (partialV (a ∘ e.symm))) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      p.1 + ℓ ≤ (e.symm ((e p).1, p.2 + 2*h)).1} ≤
      ENNReal.ofReal (2 * k * ∫ p, partialV (a ∘ e.symm) p) := by
  sorry

/-- The second case of (2) is bounded by two one-sided maximal estimates, first in `u` and
then in `v`. -/
theorem volume_increment_not_reaching_le {a b : ℝ × ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    {C : ℝ≥0} (hb : LipschitzWith C b) (hbu : ∀ v, Antitone fun u => b (u, v))
    (hbv : ∀ u, Monotone fun v => b (u, v)) (hint : Integrable (fun p => -partialU b p))
    (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (he : ∀ p, e p = (p.1 - 2 * k * b p, p.2))
    (hU : ∀ w : ℝ, Monotone fun v => (e.symm (w, v)).1) :
    volume {p : ℝ × ℝ | ∃ ℓ h, ForwardWitness a b k p ℓ h ∧
      (e.symm ((e p).1, p.2 + 2*h)).1 < p.1 + ℓ} ≤
      ENNReal.ofReal (4 * k * ∫ p, -partialU b p) := by
  sorry

/-- Lemma 1 of *Mixing by turns and shears in two directions*. -/
theorem increments_bound : IncrementsBound := by
  sorry

end Bressan.TwoDirections
