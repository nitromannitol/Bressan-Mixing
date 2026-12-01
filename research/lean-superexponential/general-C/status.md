DONE (integration) — `225526e` on `lean/superexp-ambrosio` (after merging `origin/lean/superexponential` at `2a7326f`).

- Warning: the deprecated `push_neg` in `Ambrosio/TurnUnique.lean` is now `push Not` (`ed5ea29`). `lake build Superexponential SuperexponentialSolution` succeeds with zero warnings (every `Ambrosio/*.lean` file was also rechecked with `lake env lean`, no output), and there is no `sorry` in the library.
- Comparator (`0c28c72`): `SuperexponentialChallenge.lean` now also states `Superexponential.Ambrosio.main_ambrosio : Main` and `shiftUniqueness`, `shiftStability`, `turnUniqueness`, `turnStability`, with two new Mathlib-only verbatim copies, `SuperexponentialChallenge/AppendixFields.lean` and `SuperexponentialChallenge/AmbrosioStatements.lean` (copies of `AppendixFields.lean` and `Ambrosio/Statements.lean` minus their import, checked with `diff`); the five names are in `comparator-superexponential.json` (17 theorems); `SuperexponentialSolution.lean` imports the library as before (docstring updated). Run locally with the tools of `~/.cache/bressan-ci` (`lake env comparator comparator-superexponential.json`): "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!".
- Axioms (`800caed`): the five names added to `scripts/AxiomsSuperexponential.lean`; output (17 lines, the count the CI checks):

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
'Superexponential.Ambrosio.main_ambrosio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.shiftUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.shiftStability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.turnUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.turnStability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Lean README (`225526e`): three rows in the table of the first section (Theorem 1.2 by the paper's route; Ambrosio's 6.4 and 6.6 for the fields of Lemma A.1), the counts (seventeen theorems, six challenge files), the remark under Lemma A.1 (uniqueness is formalized only for these fields), and the route bullet: Lean proves Theorem 1.2 twice, how the Lean route differs from the paper's text, and that Ambrosio's theorems are proved only for these fields.
- Generalization stopped as instructed: the uncommitted drafts of a time-dependent version were deleted, nothing of them was committed.

DONE — `bfb2314` on `lean/superexp-ambrosio`: `Superexponential.Ambrosio.main_ambrosio : Main`, Theorem 1.2 proved the way Appendix A proves it. Axiom check (`#print axioms`, after `lake build Superexponential`, 8817 jobs, success):

```
'Superexponential.Ambrosio.main_ambrosio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.turnUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.turnStability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.shiftUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.shiftStability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# General C status (Ambrosio's theory as Appendix A uses it)

Updated: 2026-12-01 15:20

## The result

`main_ambrosio : Main := main_of_turn turnUniqueness turnStability` (`Ambrosio/Main.lean`), where
`main_of_ambrosio` (`Ambrosio/Assembly.lean`) follows the paper's proof: `n = ⌈2M⌉`, `J = n`,
Proposition 1.3 (General A's `discrete`), Lemma A.1 (General B's `shiftFieldStatic`,
`turnFieldStatic`, `shiftFieldFlow`, `turnFieldFlow`: each move is the time-one map of the regular
Lagrangian flow of a divergence-free BV field with `|Dv|(𝕋²) ≤ 8 cost`), spatial mollification
(the cost does not increase), the special cases of Ambrosio's uniqueness (6.4) and stability (6.6)
for the fields of the moves (so the time-one maps of the mollified flows converge in measure to the
regular Lagrangian flow, hence to the move), the flows run one after another, the symmetric
difference with `A_h` is small because its boundary is null, and the chord estimate; constant
`C = 48 C₁` as in the paper. No `sorry`, no new axioms, imports only Mathlib, `Statement.lean`
unchanged.

| Statement | Content | Commit (who) |
|---|---|---|
| `shiftUniqueness`, `shiftStability` | 6.4 and 6.6 for the shift field | `aacc0f7` (C-w2) |
| `turnStability` | 6.6 for the turn field: phase–action argument | `4a54352`, `8650c1d`, `980f3f3` (C-w3, C-w2) |
| `turnUniqueness` | 6.4 for the turn field: action conserved, phase advances, along a.e. trajectory | `af12fd7`, `ac965fb`, `b66bad9` (General C), `bfb2314` (C-w1) |
| `mollifySmooth`, `mollifyDivergenceFree`, `mollifyCost` | mollification | `90ae2e8` (C-w2) |
| `smoothFlows`, `flowsOfFields` | smooth (`C^∞`) dependence of flows on initial data | `9be6579` (C-w1) |
| `flowsDescend`, `movesPreserveArea`, `movesContinuousInMeasure` | descent to the torus; the moves | `7b2ffd2` (C-w1) |
| `main_of_ambrosio`, chord variant | assembly | `347128f` (General C) |
| `main_of_turn`, `main_ambrosio` | final | `5a2155a`, `bfb2314` (General C) |

Merges of the other generals' work: `11d5644`, `b39a777`, `7ac1e07` (`origin/lean/superexponential`).

## Workers

- C-w1: done (tasks 1–3); session closed.
- C-w3: done; session closed.
- C-w2: independent read-only audit of the statements against the paper and Ambrosio
  (`w2-task3.md` → `w2-audit.md`), in progress.

## Next (more generality, as time allows)

The paper applies Ambrosio's theorems to the time-dependent field `b`; the Lean route applies them
to each move's autonomous field and composes (mathematically the same, since the time profiles have
disjoint supports). Next step under consideration: state and prove the time-dependent version
literally (regular Lagrangian flows of `b(t, x) = Σ χ_k(t) v_k(x)`), after the audit.

## Blockers

None.
