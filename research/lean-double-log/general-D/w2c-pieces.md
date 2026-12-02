# w2c pieces (D-w2, task `frozenFieldStep_of`)

Design (all in namespace `Bressan.DoubleLog`; main file `Glue.lean`, mine):
* `θ₀(x) = β(x₀/2ρ) β(x₁/2ρ)`, pieces indexed by `p = (ℓ,k) : (Fin N × Fin N) × (Fin 2 → ℤ)` with centre `gridLatt ξ ρ p = y_ℓ - k`
  and `P_p(x) = P_ℓ(x + lattice k)`, `P_ℓ = θ₀(· - y_ℓ) q_ℓ`, `w = v - ∇^⊥(∑' p, P_p)`.
* `Sh d z = ∑_ℓ ∑'_k (A_ℓ (fun x => d (x - lattice k)) (z + lattice k) + H_ℓ (z + lattice k))`, where
  `A_ℓ d z = θ₀(z - y_ℓ) * ∫⁻ s, shearKernel d (ball y_ℓ (4ρ) ∩ {0 < d}) n_ℓ g_ℓ' (z + s•n_ℓ) s`
  and `H_ℓ` = bounded part + gluing part (independent of `d`).
* Averaging: `∫_cell ∑'_k G(z + k) = ∫ G` (unfolding), swap `c`/`z` with `AreaMap.volume_centers`, Lemma 9 integrated.

## Pieces I (D-w2) have ALREADY delegated to my own sub-agents (no need for you to take them)
1. `Bump.lean`: 
```lean
theorem exists_bump : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, 0 ≤ β s ∧ β s ≤ 1) ∧
    (∀ s, 3 / 4 ≤ |s| → β s = 0) ∧ (∀ s, HasSum (fun k : ℤ => β (s - k)) 1) ∧
    (∀ s, |deriv β s| ≤ 4) ∧ (∀ s, |deriv (deriv β) s| ≤ 40)
```
   (β = F(s+1/2) - F(s-1/2), F = two moving averages of a smooth step; derivative bounds 4 and 32 explicit.)
2. `LocalStream.lean`:
```lean
theorem exists_localStream {y : Plane} {R : ℝ} {u : Plane → Plane}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball y R)) (hdiv : ∀ x ∈ Metric.ball y R, Bressan.divergence u x = 0) :
    ∃ q : Plane → ℝ, ContDiffOn ℝ ∞ q (Metric.ball y R) ∧ ∀ x ∈ Metric.ball y R,
      u x 0 = -(fderiv ℝ q x (EuclideanSpace.single 1 1)) ∧ u x 1 = fderiv ℝ q x (EuclideanSpace.single 0 1)
```
3. `Theta.lean`: `theta`, `BumpSpec`, `contDiff_theta`, `theta_eq_zero` (zero outside `5ρ/2`), `‖fderiv θ‖ ≤ 3/ρ`,
   `‖fderiv (fderiv θ)‖ ≤ 20/ρ²`, Lipschitz bound, and `hasSum_theta_grid : HasSum (fun p => theta β ρ (x - gridLatt ξ ρ p)) 1`.
4. `Locfin.lean`: locally finite sums `∑' p, P p` of smooth functions are smooth with `fderiv` = finite sum;
   `finite_near_gridLatt`, `exists_finset_eventually_zero` (from `card_le_of_near`).

## Pieces I would like SOMEONE ELSE to prove (separate files you can import; I only need the statements)
### P5 (`CellUnfold.lean`, imports `Bressan.DoubleLog.Grid`): unfolding of the lattice sum over the cell
(the proof of `lintegral_eq_tsum_cell` without the periodicity hypothesis)
```lean
theorem lintegral_cell_tsum_shift {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in unitCell, ∑' k : Fin 2 → ℤ, g (z + lattice k) = ∫⁻ z, g z
```
### P6 (`CenterSwap.lean`, imports `Bressan.DoubleLog.MovingDist`): average over the centres of the disks
```lean
theorem lintegral_centers_le (Φ : AreaMap) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    {K : Plane → Plane → ℝ≥0∞} (hK : Measurable (fun q : Plane × Plane => K q.1 q.2))
    {H : Plane → ℝ≥0∞} (hH : Measurable H)
    (hKH : ∀ c x, K c x ≤ if x ∈ Φ '' periodicBall c ρ then H x else 0) :
    ∫⁻ c in unitCell, ∫⁻ x, K c x ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ x, H x
```
(Tonelli in `(c,x)`, then `AreaMap.volume_centers`; measurability of `{(c,x) | x ∈ Φ(B_ρ(c))}` from `measurableSet_moving`
with the constant family `Ψ _ = Φ`.)  Also an `=`-version for `K c x = if x ∈ Φ '' periodicBall c ρ then H x else 0` is useful.
### P7 (DONE by D-w2: `ShearKernel.lean`) (`ShearKernel.lean`, imports `Bressan.DoubleLog.Slice`): Lemma 9 with a distance *function* `d` instead of a set
```lean
open Classical in
def shearKernel (d : Plane → ℝ) (U : Set Plane) (n : Plane) (g : ℝ → ℝ) (x : Plane) (s : ℝ) : ℝ≥0∞ :=
  if x ∈ U then ENNReal.ofReal (varpi s (d x)) * ENNReal.ofReal |deriv g (inner ℝ x n)| else 0

theorem sliceKernel_eq (S U : Set Plane) (n : Plane) (g : ℝ → ℝ) :
    sliceKernel S U n g = shearKernel (fun x => Metric.infDist x S) U n g := rfl

theorem measurable_shearKernel {d : Plane → ℝ} (hd : Measurable d) {U : Set Plane} (hU : MeasurableSet U)
    (n : Plane) (g : ℝ → ℝ) : Measurable (fun p : Plane × ℝ => shearKernel d U n g p.1 p.2)

/-- the parametric version (needed for the measurability clause of `FrozenFieldStep`) -/
theorem measurable_shearKernel_param {α : Type*} [MeasurableSpace α] {D : α → Plane → ℝ}
    (hD : Measurable (fun q : α × Plane => D q.1 q.2)) {U : α → Set Plane}
    (hU : MeasurableSet {q : α × Plane | q.2 ∈ U q.1}) (n : Plane) (g : ℝ → ℝ) :
    Measurable (fun q : α × Plane × ℝ => shearKernel (D q.1) (U q.1) n g q.2.1 q.2.2)

/-- Tonelli twice and translation invariance (steps e1–e3, `step3` of `slice_bound`), for any measurable `d ≥ 0`. -/
theorem lintegral_shearKernel_le {d : Plane → ℝ} (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    {U : Set Plane} (hU : MeasurableSet U) (n : Plane) (g : ℝ → ℝ) :
    ∫⁻ z, ∫⁻ s, shearKernel d U n g (z + s • n) s ≤ 11 * ∫⁻ x in U, ENNReal.ofReal |deriv g (inner ℝ x n)|
```
(`slice_bound` already contains this computation with `d = infDist · Oᶜ`; `h11`, `lintegral_varpi_le` are in `Slice.lean`.)

## What I keep
`Sh` and its measurability/periodicity clauses; the pointwise deformation bound (decomposition of `w z - w p`);
the `L¹` bound `∫_cell |v - w|` from Poincaré (`poincare_ball`, sup form) and the pieces; the assembly of the averaging bound.
