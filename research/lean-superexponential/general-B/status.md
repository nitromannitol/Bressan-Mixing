DONE (integration) — final commit 09f1304 on lean/superexp-appendix (pushed), on top of origin/lean/superexponential 42ee8aa (fast-forward). Updated 2026-12-01 14:56 EST.

## Integration follow-up (integration.md)

1. Warnings: the 11 warnings of `Superexponential/Smoothing/` are fixed (8654979); `lake build Superexponential SuperexponentialSolution` prints no warning.
2. Attribution: every file of `Superexponential/Smoothing/` says in its module docstring that it is adapted from the file of the same name in `lean/Bressan/` (`Base.lean` from `Statement.lean`) (f7f7956).
3. Comparator: `lean/SuperexponentialChallenge.lean`, `lean/SuperexponentialSolution.lean`, `lean/comparator-superexponential.json` (12 theorems), and the two libraries in `lean/lakefile.toml` (challenge not a default target, solution a default target) (e539d33, 09f1304). Run locally with the tools of `~/.cache/bressan-ci` (`lake env comparator comparator-superexponential.json`): "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!".
   QUESTION (FYI, no action needed unless you object): the challenge cannot be a single file. Lean shares the auxiliary lemmas it generates for a definition (e.g. for the numeral `2 : ℝ` or `Fact (1 ≤ 2)`) with earlier definitions of the same file, so a one-file copy gave `swapSub` the auxiliary lemma `stripes._proof_2` instead of the library's `generic._proof_1` (and `DivergenceFree` reused `cost._proof_1/2`), and the comparator rejected it. So `SuperexponentialChallenge.lean` (the statements) imports four Mathlib-only files `SuperexponentialChallenge/{Statement,Torus,Appendix,Section2Defs}.lean`, each a verbatim copy of one library file (checked: the `pp.all` forms of all definitions agree with the library's). The challenge as a whole depends only on Mathlib.
   Not done (outside the follow-up): the CI workflows (`.github/workflows/lean.yml`, `comparator.yml`) still check only `Bressan`, `Solution.lean` and `comparator.json`; adding `Superexponential`, `scripts/AxiomsSuperexponential.lean` (12 lines) and `comparator-superexponential.json` there would be the natural next step.
4. Axiom script `lean/scripts/AxiomsSuperexponential.lean` (6f27d8e), output:
```
'Superexponential.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.movesAreFlows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.totalCost_refine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_fixes_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_shifts_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.direct_stripes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_eq_direct_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_stripes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.refine_image_stripes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
5. README: new first section "Superexponential mixing with shears and rotations" in `lean/README.md` (4fe610c, 09f1304), with the table, one bullet per result, and the route of Theorem 1.2; the existing introduction now sits under a heading "Earlier papers".

DONE — final commit 012dd02 on lean/superexp-appendix (pushed), which includes General A's branch (merge 7a9db8c of c0d6b23).

`lake build Superexponential` succeeds; no `sorry`, `admit`, `axiom` or `native_decide` in `lean/Superexponential/`; every file is imported from the root; the library imports only Mathlib.

```
#print axioms Superexponential.movesAreFlows
'Superexponential.movesAreFlows' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Superexponential.main_of_discrete
'Superexponential.main_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Superexponential.main
'Superexponential.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Lemma A.1: `theorem movesAreFlows : MovesAreFlows` (`lean/Superexponential/AppendixProof.lean`).
- Theorem 1.2 from Proposition 1.3: `theorem main_of_discrete : Discrete → Main` (`MainTheorem.lean`).
- Theorem 1.2: `theorem main : Main := main_of_discrete discrete` (`lean/Superexponential/Main.lean`).

# General B status (Appendix A and Theorem 1.2)

Updated: 2026-12-01 14:38 EST

## Plan

- The smooth realization of moves and the chord estimate reuse the older formalization: its
  files realizing turns and strip translations by smooth flows (the import closure of
  `Bressan.ShortPaperTurn`; 84 files remain after removing the unused copy of ShortPaperTurn) are copied by script into `lean/Superexponential/Smoothing/`
  (namespace `Superexponential.Smoothing`, imports only Mathlib; old Statement definitions they use
  are in `Smoothing/Base.lean`). It builds.
- Theorem 1.2 = `main_of_steps` (General B) from three fixed interface statements in
  `lean/Superexponential/Steps.lean`: `SmoothRealization` (w2), `ComposeInjective` and
  `ChordEstimate` (w3).
- Lemma A.1 = `movesAreFlows_of_fields` (done) from four fixed statements in
  `lean/Superexponential/AppendixFields.lean`: `TurnFieldStatic` (w1), `TurnFieldFlow` (w2, phase 2),
  `ShiftFieldStatic`, `ShiftFieldFlow` (w3, phase 2).

## Statements (committed in 45d76a3, e6841bf)

Lemma A.1 (`lean/Superexponential/Appendix.lean`):
```lean
def IsPeriodicTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Plane → E) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ p k, φ (p + lattice k) = φ p

def DivergenceFree (v : TwoTorus → Plane) : Prop :=
  ∀ φ : Plane → ℝ, IsPeriodicTest φ → ∫ p in unitCell, fderiv ℝ φ p (v (project p)) = 0

def totalVariation (v : TwoTorus → Plane) : ℝ≥0∞ :=
  ⨆ (ψ : Fin 2 → Plane → Plane) (_ : ∀ i, IsPeriodicTest (ψ i))
    (_ : ∀ p, ∑ i, ‖ψ i p‖ ^ 2 ≤ 1),
    ENNReal.ofReal (∫ p in unitCell, ∑ i, v (project p) i * divergence (ψ i) p)

structure IsRegularLagrangianFlow (v : Plane → Plane) (X : ℝ → Plane → Plane) : Prop where
  measurable : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (X t)
  continuousOn : ∀ x, ContinuousOn (fun t => X t x) (Icc 0 1)
  solves : ∀ᵐ x, ∀ t ∈ Icc (0 : ℝ) 1,
    IntervalIntegrable (fun τ => v (X τ x)) volume 0 t ∧
      X t x = x + ∫ τ in (0 : ℝ)..t, v (X τ x)
  regular : ∃ (A : ℕ → Set Plane) (C : ℕ → ℝ≥0∞), Monotone A ∧ (∀ h, MeasurableSet (A h)) ∧
    (⋃ h, A h) = univ ∧ (∀ h, C h ≠ ⊤) ∧
    ∀ h, ∀ t ∈ Icc (0 : ℝ) 1, (volume.restrict (A h)).map (X t) ≤ C h • volume

def MovesAreFlows : Prop :=
  ∀ m : Move, m.Valid → ∃ v : TwoTorus → Plane,
    Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ DivergenceFree v ∧
      totalVariation v ≤ ENNReal.ofReal (8 * m.cost) ∧
      ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ x, project (X 1 x) = m.map (project x)
```
(`project p = (↑(p 0), ↑(p 1))` in `Torus.lean`.) The regularity condition is Ambrosio's (6.1)
in measure form (equivalent for measurable `X t`); `A = ℝ²` for the periodic lift.

Interfaces for Theorem 1.2 (`lean/Superexponential/Steps.lean`):
```lean
def SmoothRealization : Prop :=
  ∃ C > (0 : ℝ), ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → ∀ η > (0 : ℝ),
    ∃ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (G : Set TwoTorus),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
      MeasurePreserving Φ volume volume ∧ (∀ p, project (X.trajectory 1 p) = Φ (project p)) ∧
      volume.real G ≤ η ∧ (∀ z ∉ G, Φ z = compose ms z) ∧ cost X ≤ C * totalCost ms

def ComposeInjective : Prop :=
  ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → Function.Injective (compose ms)

def ChordEstimate : Prop :=
  ∀ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (F : TwoTorus → TwoTorus)
    (G : Set TwoTorus) (N : ℕ) (r η : ℝ),
    MeasurePreserving Φ volume volume → (∀ p, project (X.trajectory 1 p) = Φ (project p)) →
    volume.real G ≤ η → (∀ z ∉ G, Φ z = F z) → Function.Injective F →
    volume ((F '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0 → 0 < N → 0 < r → r ≤ 1 →
    ∀ p : Plane, deviation X r p ≤ 1 / (2 * Real.pi * r * N) + 8 * η / (Real.pi * r ^ 2)
```

## Workers

- B-w1: all done and committed (`turnFieldStatic` 277432f, `turnFlowCompression_of_centered` b2532e2); session killed.
- B-w2: all done and committed (`smoothRealization` ce2ec77, `turnFieldFlow_of_compression` 2aeb19d); session killed.
- B-w3: all done and committed (`chordEstimate`, `composeInjective`, `shiftFieldStatic`, `shiftFieldFlow`, `centeredTurnFlowRegular` ee1c481); session killed.
- General B: `main_of_steps : SmoothRealization → ComposeInjective → ChordEstimate → Discrete → Main` DONE (0923f4e). Explicit turn flow defined (`TurnFlowDefs.lean`, 07456b5) for w2's phase 2.

## Lemma A.1: the chain

`MovesAreFlows` = `movesAreFlows_of_fields shiftFieldStatic shiftFieldFlow turnFieldStatic turnFieldFlow`;
`turnFieldFlow` = `turnFieldFlow_of_compression (turnFlowCompression_of_centered centeredTurnFlowRegular)`
All committed: `turnFieldFlow` and `movesAreFlows` in `AppendixProof.lean` (012dd02).

## Theorem 1.2: DONE

`Superexponential.main_of_discrete : Discrete → Main` in `lean/Superexponential/MainTheorem.lean`
(faaac67); `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

## Commits

- 20da8fb port of the smoothing files (`Superexponential/Smoothing/`)
- 45d76a3 statements of Lemma A.1 and of the steps of Theorem 1.2
- e6841bf fields of Lemma A.1, four statements, `movesAreFlows_of_fields`
- 0923f4e `main_of_steps`
- 07456b5 turn flow definitions
- 4f40aa4 `chordEstimate`, `composeInjective` (w3)
- ce2ec77 `smoothRealization` (w2)
- faaac67 `main_of_discrete`
- dcc9d33 `shiftFieldStatic` (w3)
- 2b1d34c statement `CenteredTurnFlowRegular`
- 06b3d84 `shiftFieldFlow` (w3)
- 277432f `turnFieldStatic` (w1)
- d495d77 statement `TurnFlowCompression`
- ee1c481 `centeredTurnFlowRegular` (w3)
- b2532e2 `turnFlowCompression_of_centered` (w1)
- f5c7a8d remove unused `Smoothing/ShortPaperTurn.lean` and `SmoothingAll.lean`
- 868d7c3 rename `pt` → `planePoint` in the shift files (clash with Section 2)
- 7a9db8c merge of General A's branch (c0d6b23)
- 2aeb19d `turnFieldFlow_of_compression` (w2)
- 012dd02 `movesAreFlows`, `main`, root imports everything

## Blockers

None.
