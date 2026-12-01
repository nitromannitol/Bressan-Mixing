# Task C-w2, part 2: the mollified turn flow nearly conserves the Hamiltonian (`TurnHamiltonian.lean`)

Same setting and rules as your first task (`w2-task.md`). Your mollification files are reviewed
and committed (`90ae2e8`); do not edit them any more (import them). This is part B of C-w3's task
(`w3-task.md`, fact 4), reassigned to you; C-w3 works on parts A and C and owns
`TurnDefs.lean`, `TurnPhase.lean`, `TurnStability.lean`. Read `w3-task.md` (section "The
mathematics") and `lean/Superexponential/Ambrosio/TurnDefs.lean` (C-w3's definitions, which you
import and must not edit).

## File you own (new)

`lean/Superexponential/Ambrosio/TurnHamiltonian.lean` (split into `TurnHamiltonian*.lean` if
long). Namespace `Superexponential.Ambrosio.Turn`; helpers private or in a sub-namespace.

## Target

```lean
theorem hamiltonianConserved {a₁ a₂ ℓ : ℝ} (ccw : Bool) (h₀ : 0 < ℓ) (h₁ : ℓ ≤ 1) :
    HamiltonianConserved a₁ a₂ ℓ ccw
```
with (in `TurnDefs.lean`)
```lean
def hamiltonian (a₁ a₂ ℓ : ℝ) (x : Plane) : ℝ :=
  min (dist (project x) (turnCenter a₁ a₂ ℓ)) (ℓ / 2) ^ 2

def HamiltonianConserved (a₁ a₂ ℓ : ℝ) (ccw : Bool) : Prop :=
  ∀ δ > (0 : ℝ), ∀ φ : ℝ → Plane → Plane,
    IsFlow (mollify δ (turnField a₁ a₂ ℓ ccw ∘ project)) φ →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
        |hamiltonian a₁ a₂ ℓ (φ t x) - hamiltonian a₁ a₂ ℓ x| ≤ 2 * ℓ * δ
```

## Proof

Write `H := hamiltonian a₁ a₂ ℓ`, `u := turnField a₁ a₂ ℓ ccw ∘ project`, `σ := sgn ccw`,
`J (a, b) := (-b, a)`, `ρ := (bump δ).normed volume`, and `H_δ x := ∫ ρ(y) H(x - y) dy`.

1. `H` is periodic and `ℓ`-Lipschitz (the torus distance to the center is 1-Lipschitz for the
   Euclidean distance of the plane, and `s ↦ min s (ℓ/2) ^ 2` is `ℓ`-Lipschitz on `[0, ∞)`). Hence
   `|H_δ x - H x| ≤ ℓ δ` (the bump is nonnegative, of integral one, supported in the ball of radius
   `δ`).
2. `H_δ` is smooth (`HasCompactSupport.contDiff_convolution_left`, as in your `MollifyBasic.lean`).
3. **The key identity** `mollify δ u x = σ • J (∇H_δ x)` for every `x`, that is
   `(mollify δ u x) 0 = -σ ∂₁H_δ x` and `(mollify δ u x) 1 = σ ∂₀H_δ x`. Proof: differentiate the
   convolution in the bump, `∂ⱼH_δ x = ∫ ∂ⱼρ(x - z) H(z) dz`
   (`HasCompactSupport.hasFDerivAt_convolution_left`), then integrate by parts against the Lipschitz
   function `H`: `∫ ∂ⱼρ(x - z) H(z) dz = ∫ ρ(x - z) ∂ⱼH(z) dz` with `∂ⱼH` the derivative of `H`
   where it exists (Rademacher's file `Mathlib/Analysis/Calculus/Rademacher.lean` has
   `integral_lineDeriv_mul_eq`; or use Fubini and the one-dimensional
   `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, or your `cell_ibp`-style
   argument). Finally `u = σ J ∇H` almost everywhere: in centered coordinates `y` (the centered
   representative, `centered` in `AppendixFields.lean`) `H = min(max|y₀| |y₁|, ℓ/2)²`, so on the open
   triangle `|y₁| < |y₀| < ℓ/2` it is `y₀²` with gradient `(2y₀, 0)` and `J(2y₀, 0) = (0, 2y₀)`; on
   `|y₀| < |y₁| < ℓ/2` it is `y₁²` with gradient `(0, 2y₁)` and `J(0, 2y₁) = (-2y₁, 0)`; outside
   the closed square it is the constant `ℓ²/4` and `u = 0`. This matches `turnField` except on the
   diagonals, the boundary of the square and the lines where the centered representative jumps, a
   null set. (C-w3 has torus–centered coordinate lemmas in progress — look at
   `TurnPhase.lean`/`TurnStability.lean` in the worktree and ask C-w3 through General C if you want
   to share them; do not edit C-w3's files.)
4. Along a flow `φ` of `mollify δ u`, `d/dt H_δ(φ t x) = ⟨∇H_δ, σ J ∇H_δ⟩ = 0` on `[0, 1]`, so
   `H_δ (φ t x) = H_δ x` (`constant_of_derivWithin_zero` or the mean value inequality), and with 1:
   `|H(φ t x) - H x| ≤ 2ℓδ`.

## Report

Append a section "Part 2" to `research/lean-superexponential/general-C/w2-report.md` with the
theorem name, files, difficulties and `#print axioms hamiltonianConserved`. Then stop.
