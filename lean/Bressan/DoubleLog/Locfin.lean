import Bressan.DoubleLog.Grid

/-!
# Locally finite sums and the grid family

Generic facts: if near `x` all but finitely many terms of a family `P p` vanish identically
(on one neighbourhood of `x`), then `∑' p, P p` is smooth and its derivative is the finite sum.
For the grid family `p = (ℓ, k)` with centres `gridLatt ξ ρ p`, a family supported in the balls
`B_s(gridLatt ξ ρ p)` is locally finite (`exists_finset_eventually_zero`), by `card_le_of_near`.
-/

open Filter Topology
open scoped ContDiff ENNReal
namespace Bressan.DoubleLog

section Generic
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ι → Plane → E}

omit [NormedSpace ℝ E] in
/-- Near `x`, the sum `∑' p, P p` is the finite sum over `F`. -/
theorem tsum_eq_sum_of_eventually {x : Plane} {F : Finset ι}
    (hF : ∀ᶠ y in 𝓝 x, ∀ p ∉ F, P p y = 0) :
    ∀ᶠ y in 𝓝 x, ∑' p, P p y = ∑ p ∈ F, P p y :=
  hF.mono fun _ hy => tsum_eq_sum hy

/-- A locally finite sum of smooth functions is smooth. -/
theorem contDiff_tsum_of_locallyFinite (hP : ∀ p, ContDiff ℝ ∞ (P p))
    (hloc : ∀ x, ∃ F : Finset ι, ∀ᶠ y in 𝓝 x, ∀ p ∉ F, P p y = 0) :
    ContDiff ℝ ∞ (fun y => ∑' p, P p y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨F, hF⟩ := hloc x
  have h : ContDiffAt ℝ ∞ (fun y => ∑ p ∈ F, P p y) x :=
    (ContDiff.sum fun p _ => hP p).contDiffAt
  exact h.congr_of_eventuallyEq (tsum_eq_sum_of_eventually hF)

/-- The derivative of a locally finite sum is the finite sum of the derivatives. -/
theorem fderiv_tsum_eq_sum (hP : ∀ p, ContDiff ℝ ∞ (P p)) {x : Plane} {F : Finset ι}
    (hF : ∀ᶠ y in 𝓝 x, ∀ p ∉ F, P p y = 0) :
    fderiv ℝ (fun y => ∑' p, P p y) x = ∑ p ∈ F, fderiv ℝ (P p) x := by
  rw [Filter.EventuallyEq.fderiv_eq (tsum_eq_sum_of_eventually hF)]
  exact fderiv_fun_sum fun p _ => ((hP p).differentiable (by simp)).differentiableAt
end Generic

/-- The set of pairs `(ℓ, k)` with `x ∈ B_s(y_ℓ - k)` is finite (uses `card_le_of_near`). -/
theorem finite_near_gridLatt {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) (ξ x : Plane)
    (s : ℝ) :
    {p : (Fin N × Fin N) × (Fin 2 → ℤ) | x ∈ Metric.ball (gridLatt ξ ρ p) s}.Finite := by
  by_cases hs : 0 ≤ s
  swap
  · convert Set.finite_empty
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact absurd (Metric.mem_ball.1 h) (by have := dist_nonneg (x := x) (y := gridLatt ξ ρ p); linarith)
  by_contra hinf
  set c : ℝ := Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2) with hc
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈c⌉₊ + 1)
  have hnear : ∀ p ∈ F, x + lattice p.2 ∈ Metric.ball (gridPt ξ ρ p.1) s := by
    intro p hp
    have h := hFsub hp
    simp only [Set.mem_setOf_eq, Metric.mem_ball] at h ⊢
    rw [dist_eq_norm] at h ⊢
    have : gridPt ξ ρ p.1 - (x + lattice p.2) = gridLatt ξ ρ p - x := by
      simp only [gridLatt]; abel
    rw [← norm_neg, neg_sub, this, norm_sub_rev]
    exact h
  have h := card_le_of_near hN hρ ξ x hs F hnear
  have hc0 : 0 ≤ c := by positivity
  have h2 := ENNReal.toReal_le_of_le_ofReal hc0 h
  rw [ENNReal.toReal_natCast, hFcard] at h2
  have h3 := Nat.le_ceil c
  push_cast at h2
  linarith

/-- Local finiteness for a grid family: if `P p` vanishes outside `B_s(y_ℓ - k)` (the centre
`gridLatt ξ ρ p`), then near every `x` all but finitely many `P p` vanish, on one neighbourhood
of `x`. -/
theorem exists_finset_eventually_zero {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) (ξ : Plane)
    {s : ℝ} {E : Type*} [Zero E] (P : (Fin N × Fin N) × (Fin 2 → ℤ) → Plane → E)
    (hsupp : ∀ p x, x ∉ Metric.ball (gridLatt ξ ρ p) s → P p x = 0) (x : Plane) :
    ∃ F : Finset ((Fin N × Fin N) × (Fin 2 → ℤ)), ∀ᶠ y in 𝓝 x, ∀ p ∉ F, P p y = 0 := by
  obtain ⟨F, hF⟩ := (finite_near_gridLatt hN hρ ξ x (s + 1)).exists_finset_coe
  refine ⟨F, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy p hp
  apply hsupp
  intro hyp
  apply hp
  rw [← Finset.mem_coe, hF]
  simp only [Set.mem_setOf_eq, Metric.mem_ball] at hy hyp ⊢
  calc dist x (gridLatt ξ ρ p) ≤ dist x y + dist y (gridLatt ξ ρ p) := dist_triangle _ _ _
    _ < 1 + s := by rw [dist_comm]; linarith
    _ = s + 1 := add_comm _ _

end Bressan.DoubleLog
