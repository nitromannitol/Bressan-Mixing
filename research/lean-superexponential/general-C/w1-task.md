# Task C-w1: smooth dependence of flows on initial data (`SmoothFlows`, `FlowsOfFields`)

You are a worker of General C. You prove two fixed Lean statements. You do not commit or push
(General C does). Stop when your report is written.

## Setting

- Worktree `~/bressan-lean-C`, Lean package `lean/`. Mathlib is prebuilt; never run
  `lake exe cache get`, never delete `.lake`, do not clone. About 6 GB of disk are free.
- The library `lean/Superexponential/` **imports only Mathlib** (and its own files). Never import
  `Bressan.*`. You may read and copy code from the old library `lean/Bressan/` into your own files.
- Read first: `lean/Superexponential/Statement.lean` (`Plane`, `lattice`, `IncompressibleFlow`,
  `cost`, `gradientSize`, `divergence`, `unitCell`) and
  `lean/Superexponential/Ambrosio/Statements.lean` (your two targets `SmoothFlows` and
  `FlowsOfFields`, and `IsFlow`). Do not edit either file.
- Build the modules you import with `cd ~/bressan-lean-C/lean && lake build Superexponential.Ambrosio.Statements`
  (and `lake build Superexponential.Smoothing.Liouville` etc. for the copied smoothing files you
  use), then check your file with `lake env lean Superexponential/Ambrosio/<File>.lean`.
- Use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`.

## Files you own (create them; edit nothing else)

- `lean/Superexponential/Ambrosio/ODE.lean` — ODE basics, copied and adapted from the old library
  `lean/Bressan/PlaneODEBasic.lean`, `PlaneODEVariation.lean`, `PlaneODE.lean` (General B's copy of
  the old smoothing files in `lean/Superexponential/Smoothing/` does **not** contain these three; it
  does contain `Liouville.lean`, `FlowDivergence.lean`, `Concatenation.lean`, `FlowList.lean`,
  `PeriodicMotion.lean`, which you should import rather than copy again when they help).
- `lean/Superexponential/Ambrosio/SmoothFlow.lean` — the proof of `SmoothFlows`.
- `lean/Superexponential/Ambrosio/FlowOfField.lean` — the proof of `FlowsOfFields`.
- You may split into more files `lean/Superexponential/Ambrosio/SmoothFlow*.lean`.

Use the namespace `Superexponential.Ambrosio` (sub-namespaces are fine). Avoid clashes with names in
`Superexponential.Smoothing`.

## Targets (exact statements, in `Statements.lean`)

```lean
theorem smoothFlows : SmoothFlows
theorem flowsOfFields : FlowsOfFields
```
where
```lean
def SmoothFlows : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    ∃ φ : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry φ) ∧ (∀ x, φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (w (φ t x)) t

def FlowsOfFields : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    (∀ p, divergence w p = 0) →
    ∃ X : IncompressibleFlow, cost X ≤ ∫ p in unitCell, gradientSize (fderiv ℝ w p) ∧
      ∃ φ : ℝ → Plane → Plane, IsFlow w φ ∧ X.trajectory 1 = φ 1
```

Mathlib has Picard–Lindelöf (`IsPicardLindelof`, with Lipschitz dependence on the initial point),
Grönwall and uniqueness, but **not** smooth dependence on the initial point. The old library has
differentiability of the flow with derivative solving the variational equation
(`Bressan.PlaneODE.flow_hasFDerivAt` in `lean/Bressan/PlaneODEVariation.lean`, on the plane, on
`[0, 1]`) and Liouville's theorem (`flow_volume_image`, `det_eq_of_trace_zero`). Mathlib has the
`C^n` implicit function theorem (`Mathlib/Analysis/Calculus/ImplicitContDiff.lean`) if you prefer
that route, but the route below is the recommended one.

## Recommended proof of `SmoothFlows` (bootstrap through the variational equation)

Work in a general finite-dimensional real normed space `E` (you need `E × (E →L[ℝ] E)` and
`ℝ × E` below), with **autonomous** fields `f : E → E`, and only the **time-one map**.

1. *Global flows.* For `f` with `ContDiff ℝ 1 f` (or `∞`), bounded and globally Lipschitz, there is
   `Φ f : ℝ → E → E` with `Φ f 0 x = x` and `HasDerivAt (fun s => Φ f s x) (f (Φ f s x)) t` for all
   real `t` (negative times too), and solutions are unique. (Old `exists_solution` on `[0, 1]`
   generalizes; or use `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`
   on `[-T, T]` and glue by uniqueness, `ODE_solution_unique_of_mem_Icc`. Negative times: the flow
   of `-f`.) Lipschitz in `x`: `dist (Φ f t x) (Φ f t y) ≤ exp (K |t|) * dist x y`.
2. *Class `𝒦`*: `f : E → E` with `ContDiff ℝ ∞ f` and `HasCompactSupport f`. Such `f` is bounded and
   Lipschitz.
3. *`C¹`.* For `f ∈ 𝒦`, the time-one map `Φ f 1` is differentiable at every `x`, with derivative
   `J 1`, where `J' = Df(Φ f t x) ∘ J`, `J 0 = id` (generalize `flow_hasFDerivAt` to `E`).
4. *Augmented field.* `F (y, A) := β (y, A) • (f y, fderiv ℝ f y ∘L A)` on `E × (E →L[ℝ] E)`, with
   `β` a `ContDiffBump` (centered at `0`) equal to `1` on a ball containing every point
   `(Φ f t x, J t)` for `t ∈ [0, 1]` and `x` in a given ball `B(0, ρ)` (trajectories of `f` stay in
   a bounded set, and `‖J t‖ ≤ exp K`). Then `F ∈ 𝒦`, and for `x ∈ B(0, ρ)`,
   `Φ F 1 (x, id) = (Φ f 1 x, J 1)` by uniqueness.
5. *Induction.* `P n : ∀ E [finite-dimensional] (f ∈ 𝒦 E), ContDiff ℝ n (Φ f 1)`. `P 0`: continuity
   (step 1). `P n → P (n+1)`: `contDiff_succ_iff_fderiv`; `fderiv (Φ f 1)` agrees on `B(0, ρ)` with
   `x ↦ (Φ F 1 (x, id)).2`, which is `C^n` by `P n` for `F`; `ρ` is arbitrary
   (`contDiff_iff_contDiffAt`, `ContDiffAt.congr_of_eventuallyEq`). Hence `ContDiff ℝ ∞ (Φ f 1)`.
   (Mind universes: state `P n` for `E : Type` and note `E × (E →L[ℝ] E) : Type`.)
6. *Time as a variable.* For `f ∈ 𝒦`, the field `g (τ, y) := (0, χ τ • f y)` on `ℝ × E`, with `χ`
   smooth, compactly supported and `χ τ = τ` for `|τ| ≤ T`, is in `𝒦`, and
   `Φ g 1 (τ, x) = (τ, Φ f τ x)` for `|τ| ≤ T` (the curve `s ↦ Φ f (s τ) x` solves `y' = τ f y`).
   So `uncurry (Φ f)` is `C^∞` on `(-T, T) × E` for every `T`, hence everywhere.
7. *Localization.* For `w` smooth and `ℤ²`-periodic on `Plane`: it is bounded and Lipschitz (old
   `boundedLipschitz_of_periodic` in `lean/Bressan/PlaneODE.lean`), so it has a global flow; on
   `(-T, T) × B(0, ρ)` it agrees with the flow of `β • w ∈ 𝒦` for a bump `β` equal to `1` on a large
   ball. So `uncurry (Φ w)` is `C^∞`.

## `FlowsOfFields`

Given `w` smooth, periodic, divergence-free, and `φ` from `SmoothFlows`: let `χ : ℝ → ℝ` be a smooth
nondecreasing time profile with `χ 0 = 0`, `χ 1 = 1` (for example
`Real.smoothTransition`-based, as in `Superexponential.Smoothing.Concatenation.first`). Take
`trajectory t p := φ (χ t) p`, `velocity t p := deriv χ t • w p`. Prove the fields of
`IncompressibleFlow`: smoothness (composition), periodicity, equivariance
`φ t (p + lattice k) = φ t p + lattice k` (uniqueness of solutions), `initial`, `solves` (chain
rule), `jacobian` (Liouville: `det (fderiv (φ s)) = 1` because `div w = 0`; see old
`PlaneODEVariation.det_eq_of_trace_zero` and `Superexponential/Smoothing/Liouville.lean`), and
`preservesArea` (`det = 1` and bijectivity, `φ s` has inverse `φ (-s)`; see the change of variables
in old `PlaneODEVariation.flow_volume_image` and `Superexponential/Smoothing/PeriodicMotion.lean`).
Then `cost X = ∫₀¹ χ'(t) dt · ∫_{cell} |Dw| = ∫_{cell} |Dw|` (since `χ' ≥ 0`); `≤` suffices.
Finally `IsFlow w φ` (restrict `HasDerivAt` to `HasDerivWithinAt` on `Icc 0 1`) and
`X.trajectory 1 = φ (χ 1) = φ 1`.

## Order of work

`SmoothFlows` first: steps 1–3 (commit-ready checkpoints for General C), then 4–7. Then
`FlowsOfFields`. If a step resists for more than about an hour, write what blocks you in the report
and ask General C (it reads your screen); do not weaken the targets.

## Rules

- No `sorry`, no `axiom`, no `admit` in files you hand in. Every file must compile with
  `lake env lean`.
- Edit only your own files. Never commit or push.
- Keep each file below about 1500 lines; split otherwise.

## Report

Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-C/w1-report.md`:
what is proved (theorem names and files), what is not, the main difficulties, and the output of
`#print axioms smoothFlows` and `#print axioms flowsOfFields`. Then stop.
