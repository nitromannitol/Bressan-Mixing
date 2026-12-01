# Independent audit of the Ambrosio statements and of `main_of_ambrosio` (worker C-w2, read-only)

No Lean file was edited. The checks below used scratch files outside the repository (deleted
afterwards; the commands are listed at the end).

State audited: branch `lean/superexp-ambrosio`, HEAD `980f3f3`, plus the uncommitted working tree
at the time of the audit. The working tree has a modified `Ambrosio/Main.lean` (it adds
`main_ambrosio : Main` and imports `TurnStabilityProof` and `TurnUniqueMain`) and the untracked
`TurnUnique*.lean` files. Everything below that mentions `turnUniqueness` or `main_ambrosio`
refers to that working tree.

Sources read:

- the paper, `paper/bressan.tex`, Appendix A and Theorem 1.2 / Proposition 1.3;
- Ambrosio (2004), Definition 6.1 and Theorems 6.2, 6.4, 6.6, from the text file;
- the Lean statements named in the task.

## Overall verdict

**Faithful, with remarks. No problem found that needs a fix before this is called "Theorem 1.2
the way Appendix A proves it".**

- Every statement in `Statements.lean` is a true special case of what the paper cites. None is
  weaker in a way that matters for the paper's use. Some are weaker than Ambrosio's full
  theorems, and all of those are weakenings the paper itself makes (see remarks 1–3).
- `main_of_ambrosio` follows the paper's arithmetic exactly: `n = ⌈2M⌉`, `J = n`, the constant
  `48 C₁`, cost bounded by `8 ×` total cost, convergence in measure, the symmetric difference
  with `A_h`, then the chord estimate.
- It does **not** follow the paper literally in one respect (question 4): it applies Ambrosio's
  theorems to each move's autonomous field and composes the results, instead of applying them
  once to the time-dependent field `b`. I think this is a harmless variant and I say so plainly
  below. Calling the route "the way Appendix A proves it" is accurate for the ingredients,
  constants and order of steps, but not for the exact application of Ambrosio's theorems.

## Machine evidence

- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `main_of_turn`,
  `main_of_ambrosio`, `main_ambrosio` (working tree), `shiftUniqueness`, `shiftStability`,
  `turnUniqueness`, `turnStability`, `flowsOfFields`, `flowsDescend`, `movesPreserveArea`,
  `movesContinuousInMeasure` and `mollifyCost`.
- `grep sorry|^axiom|admit` over `Superexponential/Ambrosio/*.lean` gives no hit, nor does
  `maxHeartbeats` / `set_option`, nor `import Bressan`.
- Term-level checks at the exact types compile.
  - `shiftStability 0 1 1 …` at `MollifiedFlowsConverge (shiftField 0 1 1 ∘ project) (fun x => (Move.shift 0 1 1).map (project x))`.
  - `shift_mollifiedFlowsConverge_rlf shiftStability shiftUniqueness …`, producing convergence to `project (X 1 x)` for an arbitrary regular Lagrangian flow `X`.
  - `example : Main := main_ambrosio`.
- Non-vacuity of `IsFlow`: `main_of_ambrosio` obtains the flow `φ` from `FlowsOfFields` and
  then applies `FlowsDescend` and `MollifiedFlowsConverge` to that same `φ`. So the universal
  statements are used on real flows, not on an empty class.

## Q1. Statement by statement

### Definitions

| Item | Verdict | Remark |
|---|---|---|
| `bump δ` | faithful | For `δ > 0` it is `ContDiffBump` with inner radius `δ/2` and outer radius `δ`. `(bump δ).normed volume` is smooth, radial, nonnegative, of integral one and supported in the ball of radius `δ`: a mollifier at scale `δ`. The `else` branch (`δ ≤ 0`, an arbitrary fixed bump) is never used, because every statement quantifies over `δ > 0`. |
| `mollify δ u x = ∫ ρ_δ(y) • u (x - y) dy` | faithful | It is the convolution `u * ρ_δ`; `MollifyBasic.mollify_eq_convolution` proves this against `convolution_def`. |
| `IsFlow w φ` | faithful | `φ 0 = id` and, for every `x` and every `t ∈ [0,1]`, `HasDerivWithinAt (φ · x) (w (φ t x)) [0,1] t`. This is the classical solution of the ODE on `[0,1]`. For the mollified fields (smooth, periodic, so globally Lipschitz) it is unique, so "for every `φ` with `IsFlow`" means "for the flow". |
| `MollifiedFlowsConverge u T` | faithful, remark 2 | See below. |
| `moveField` | faithful | It is `shiftField` / `turnField` of General B. |

`MollifiedFlowsConverge` reads: for every `η > 0` there is `δ₀ > 0` such that for every
`δ ∈ (0, δ₀)` and every flow `φ` of `u * ρ_δ`, the unit-cell points whose time-one image is at
torus distance at least `η` from `T x` have area at most `η`.

- `δ → 0` is genuinely required (`∃ δ₀, ∀ δ ∈ (0, δ₀)`), and `δ₀` does not depend on `φ`.
- Using one `η` for both the distance threshold and the area bound is equivalent to convergence
  in measure: given `a` and `ε`, apply the statement with `η = min a ε`.
- The unit cell is a fundamental domain of the torus, and the torus metric is the max metric of
  the two circle factors, so this is convergence in measure on `𝕋²`.
- The set is measured with the outer measure `volume.real`, which is only stronger.

### Uniqueness and stability

| Statement | Verdict |
|---|---|
| `ShiftUniqueness` | faithful with a remark (1) |
| `TurnUniqueness` | faithful with a remark (1) |
| `ShiftStability` | faithful with a remark (2) |
| `TurnStability` | faithful with a remark (2) |
| `shift_mollifiedFlowsConverge_rlf`, `turn_mollifiedFlowsConverge_rlf` | faithful |

Checks against Ambrosio's hypotheses.

- Theorem 6.2 (i) needs `b` bounded. The fields are bounded: `|s|` for a shift, `ℓ` for a turn.
- Theorem 6.2 (ii) needs `b_t ∈ BV_loc` with `|Db_t|(B_R)` integrable in `t`, and
  `[div b_t]⁻ ∈ L¹`. The fields are autonomous, of finite total variation on the torus
  (`ShiftFieldStatic`, `TurnFieldStatic`, hence locally bounded variation on the plane), and
  divergence-free.
- Theorem 6.6 needs `b_h → b` in `L¹_loc` with `sup ‖b_h‖_∞ < ∞`. Mollification does this.
- Theorem 6.6 also needs the compression bound (6.6) for the flows of `b_h`. For smooth
  divergence-free periodic fields the flow is incompressible, so the bound holds with constant
  one. The Lean statements correctly carry no such premise.
- `IsRegularLagrangianFlow` matches Definition 6.1, with `A = ℝ²`, `T = 1`, and the fields lifted
  periodically to the plane.
  - `X(t, ·)` is measurable.
  - Every trajectory is continuous.
  - Almost every trajectory solves the integral equation with an interval-integrable integrand.
  - There are measurable `A_h ↑ ℝ²` and finite `C_h` with `(vol|_{A_h}).map (X t) ≤ C_h • vol`.
  - For continuous compactly supported test functions this is exactly (6.1), by Riesz.
  - Regularity is independent of the a.e. representative of `b` (Ambrosio's remark after
    Definition 6.1), so the Lean field values at null sets cause no trouble.

Remarks.

1. **Uniqueness statements include the identification of the time-one map.** Lean's
   `ShiftUniqueness` and `TurnUniqueness` say "every regular Lagrangian flow of the field of a
   valid move has the move as its time-one map, a.e.". Ambrosio's Theorem 6.4 says only "two
   regular Lagrangian flows agree a.e.". The Lean statement is Theorem 6.4 plus the existence
   and identification of one flow whose time-one map is the move (Lemma A.1, General B's
   `*FieldFlow`). It is a true consequence, and it is a slightly stronger package than 6.4 alone.
   It is also stated for time one only, not for the whole trajectory. The docstrings say
   "every regular Lagrangian flow … has the move as its time-one map", which is accurate.
   Suggested (optional) wording: add "(Theorem 6.4 together with Lemma A.1)" to the docstrings.
2. **Stability is the time-one, torus-distance consequence of Ambrosio's 6.6.** Ambrosio proves
   `L¹_loc` convergence of `sup_t |η_h(x)(t) - η(x)(t)|` in the plane. Lean states convergence
   in measure of `project (φ 1 x)` to `T x` in the torus metric. This is implied by Ambrosio's
   statement, and it is exactly what the paper uses ("the time-one map `Φ_δ` of `b_δ` converges
   to `Ψ` in measure"). It is weaker than 6.6 in the two respects named, which is harmless here.
3. **The statements combine existence and uniqueness.** In `moveField_converges` they are
   applied to the explicit regular Lagrangian flow `X` of General B (existence), then
   `congr_ae` replaces `project (X 1 x)` by the move. This is the paper's use of Theorems 6.2,
   6.4 and 6.6 together.

No hidden weakening found: the hypotheses are not vacuous (the flows exist and are used), the
convergence notion is convergence in measure, `IsFlow` is the classical flow, the quantifier
order is `η, δ₀, δ, φ`, and the bump is a mollifier.

### Mollification and flows

| Statement | Verdict | Remark |
|---|---|---|
| `MollifySmooth` | faithful | Smooth and `ℤ²`-periodic for every bounded measurable `v` and every `δ > 0`. |
| `MollifyDivergenceFree` | faithful | `DivergenceFree v` is the distributional notion against smooth periodic test functions. The conclusion is pointwise `divergence = 0`. |
| `MollifyCost` | faithful | `∫_{[0,1)²} |D(v*ρ_δ)| ≤ |Dv|(𝕋²)` in the extended reals. If the right side is `⊤` it is trivial. `gradientSize` is the Frobenius norm of the whole `2×2` Jacobian, and `totalVariation` is the supremum over matrix fields of Frobenius norm at most one. These match, so it is the variation measure with the Frobenius norm, the quantity in the paper. |
| `SmoothFlows` | faithful | Smooth periodic fields have global smooth flows. It is not a field of `AppendixA`; it is only used in the proof of `FlowsOfFields`. |
| `FlowsOfFields` | faithful with a remark | Remark below. |

`FlowsOfFields` says that a smooth periodic divergence-free `w` is the velocity, up to a smooth
nonnegative time profile of integral one, of an `IncompressibleFlow` whose cost is at most
`∫_{cell}|Dw|` and whose time-one map is `φ 1` for a flow `φ` of `w`. Reparametrizing time
(`velocity t = χ(t) w`, `trajectory t = φ(∫₀ᵗ χ)`) gives exactly this, with equality of cost
because `∫χ = 1`. The paper tacitly identifies the smooth time-dependent `b_δ` with this
structure; `IncompressibleFlow` is the structure the final statement `Main` is phrased in, so
the lemma is the honest bridge. The extra fields `jacobian` and `preservesArea` of the structure
hold for divergence-free flows.

## Q2. Does `main_of_ambrosio` follow the paper's proof?

| Step of the paper | In Lean | Match |
|---|---|---|
| `n = ⌈2M⌉`, `n^{-n} ≤ ε²` | `n := ⌈2*M⌉₊`; `inv_pow_self_le` gives `1/n^n ≤ (e^{-M log M})²` | same |
| Proposition 1.3 with `J = n`, total cost at most `6 C₁ M` | `disc n n` gives `totalCost ms ≤ C₁ (n+n)`; `n < 2M+1 ≤ 3M` gives `2n ≤ 6M` | same |
| `h ≤ ε²` with `1/h` an integer | `N ≥ n^n`, `h = 1/N`, `1/N ≤ ε²` | same |
| cost of the mollified field at most `8` times the cost, total `48 C₁ M` | `ApproxRealizes … (8 * totalCost ms)`; `8 · C₁ · 2n ≤ 48 C₁ M`; constant `48 * C₁` | same |
| `Φ_δ → Ψ` in measure | `approxRealizes_compose`: for every `ε, η > 0` there is a smooth flow whose time-one map descends to a measure-preserving `Φ` with `vol{ε ≤ dist(Φ z, Ψ z)} ≤ η` | same conclusion, different route (Q4) |
| `Ψ(A) = A_h`, `∂A_h` null, so `|Φ_δ(A) △ A_h|` small | `volume_real_image_symmDiff_le_of_close`: `≤ ρ + 4Nρ`, using `Ψ` measure-preserving and injective (`composeInjective`) and Proposition 1.3's null symmetric difference | same idea; `ρ` is chosen after `N`, which is the correct order |
| chord estimate on vertical chords | `deviation_le_of_symmDiff` | same |
| `|⋯| ≤ ε` for every ball of radius `ε` | the three terms are bounded by `ε/(2π)`, `ε/(2π)` and `ε`; sum at most `ε` | the arithmetic differs from the paper's `ε⁴` bookkeeping (`η = ε³/16` here), but it is proved, so harmless |

Differences, all harmless.

- The paper mollifies once, at a single scale `δ`, a single time-dependent field `b`. Lean
  chooses a scale `δ_i` for each move and never forms one `b_δ`. The concatenated flow is smooth
  and divergence-free, and its cost is the sum of the costs (`cost_append`), so the bound
  `8 ·` total cost is the same.
- Existence of the regular Lagrangian flow of each move is shown directly (General B's
  explicit flows) instead of by quoting Theorem 6.2.
- The shared statement `Main` is exactly the paper's Theorem 1.2: the ball of radius `ε` is a
  ball in the plane, which is the natural lift. At `M = 1`, `ε = 1`, where a torus ball is not
  embedded, the statement is trivial.

## Q3. Is anything in `AppendixA` stronger than needed, or false?

`AppendixA` has 15 fields. They are Lemma A.1 (four fields), Ambrosio's uniqueness and
stability (four fields), mollification (three fields), `FlowsOfFields`, `FlowsDescend`,
`MovesPreserveArea`, `MovesContinuousInMeasure`.

- All fifteen are **proved** (axiom check above, with `turnUniqueness` / `turnStability` in the
  working tree). So `AppendixA` is not a hypothesis-smuggling risk. It is a bundle used by the
  conditional theorem `main_of_ambrosio`, and `main_ambrosio : Main` has no hypothesis left.
- `MovesContinuousInMeasure` uses the outer measure of
  `{z | ∃ w, dist z w < ρ ∧ η ≤ dist (m.map z) (m.map w)}`. This is the strongest form: a bound
  on the outer measure implies the bound on any measurable subset, and a priori the set is not
  obviously Borel. It is **true**: for a shift the set lies within `ρ` of the two column edges,
  and for a turn within `ρ` of the boundary of the square. It is also **proved**. Nothing to fix.
  In the composition lemma it is used only through `measure_preimage_le_of_measurePreserving`,
  which accepts arbitrary sets.
- `FlowsDescend` is for **every** `φ` with `IsFlow w φ`. This is not stronger than needed: for a
  smooth `ℤ²`-periodic `w`, `φ 1` is determined by `IsFlow` (global uniqueness for Lipschitz
  fields), it commutes with the lattice translations, and divergence-free gives Liouville. It is
  true and proved. It is the form the consumer needs, because `FlowsOfFields` supplies a `φ`
  with `X.trajectory 1 = φ 1`.
- `MovesPreserveArea` and `MovesContinuousInMeasure` are **not hypotheses of the paper**. They
  are facts about the moves that the per-move route needs and that the paper gets for free from
  applying Ambrosio to `b`. I think this should be said in the docstring of `AppendixA` (the
  docstring currently calls the bundle "the hypotheses of the paper's proof of Theorem 1.2",
  which is not quite accurate for these two, `FlowsDescend`, and `FlowsOfFields`).

## Q4. Per-move versus time-dependent: is the route faithful?

Plainly: **it is a different application of Ambrosio's theorems, not the paper's literal one,
but it gives the same conclusion and I consider it harmless and faithful in spirit.**

- Paper: one time-dependent field `b` that runs the moves in turn, one mollification, and
  Theorems 6.2, 6.4, 6.6 applied once to `b`. The theorems give the convergence of the
  *composite* time-one map directly.
- Lean: Theorems 6.4 and 6.6 are applied to each move's autonomous field. The composition is
  handled by hand in `ApproxRealizes.comp`. If `Φ₁ → f` and `Φ₂ → g` in measure, then
  `Φ₂ ∘ Φ₁ → g ∘ f` in measure provided that
  - `Φ₁` preserves area (so the error of `Φ₂` transfers through `Φ₁`), and
  - `g` is continuous in measure at the scale of `Φ₁`'s error, since
    `g (Φ₁ z)` has to be compared with `g (f z)`.

  These are `MovesPreserveArea` and `MovesContinuousInMeasure`. In the paper they are absorbed
  into Ambrosio's theorem for `b`. They are true for shifts and turns and are proved.

Consequences.

- The Lean route needs two extra true facts about the moves that the paper does not state. This
  is the only difference of substance.
- Per-move stability needs only autonomous fields, which are simpler, and it lets General B's
  existence results be used directly. It does not use the time-dependent version of Ambrosio's
  theorems at all.
- Calling the route "the way Appendix A proves it" is fair for the ingredients (Lemma A.1,
  `n = ⌈2M⌉`, `J = n`, mollification with cost `≤ 8 ×` total cost, convergence in measure,
  `A_h` with null boundary, chord estimate, constant `48 C₁`). It would be more precise to say
  "following Appendix A, with the composition of the moves done by hand rather than by one
  application of Ambrosio's theorems to the time-dependent field". I suggest that wording for
  the docstrings of `main_of_ambrosio` and `main_ambrosio`.

## Five-bin binder table for the conditional theorems

Binders of `main_of_ambrosio (H : AppendixA) : Discrete → Main`, expanded. (`main_of_turn` has
the binders `TurnUniqueness`, `TurnStability` only; the rest of `AppendixA` is supplied by
proofs.)

| Binder | Bin | Citation |
|---|---|---|
| `Discrete` | SOURCE | Proposition 1.3 |
| `shiftStatic`, `turnStatic` | SOURCE | Lemma A.1 (bounded, divergence-free, `\|Dv\| ≤ 8 cost`) |
| `shiftFlow`, `turnFlow` | SOURCE | Lemma A.1 (flow with the move as time-one map) |
| `shiftUnique`, `turnUnique` | SOURCE | Ambrosio Theorem 6.4, with Lemma A.1 (remark 1) |
| `shiftStable`, `turnStable` | SOURCE | Ambrosio Theorem 6.6 (remark 2) |
| `mollifySmooth`, `mollifyDiv`, `mollifyCost` | SOURCE | Appendix A: "convolving `b` … gives a smooth divergence-free `b_δ` with `‖D_x b_δ‖_{L¹} ≤ …`" |
| `flows` | TYPING | `FlowsOfFields`: the smooth time-dependent field of the paper, as an `IncompressibleFlow` |
| `descend`, `movesArea`, `movesCont` | EXCESS (route), all proved | Facts about the per-move route; not premises of the paper |

Counts: SOURCE 12 (`Discrete` and the eleven others), STANDING 0, TYPING 1, RULED 0, EXCESS 3.
Every one of the 15 fields and `Discrete` is discharged by a sorry-free proof in the working
tree, so the **final** statement `main_ambrosio : Main` has no binders and no EXCESS. The three
EXCESS items matter only for how the conditional helper is described.

## Suggested documentation changes (no statement needs to change)

1. `AppendixA` docstring: say that `descend`, `movesArea`, `movesCont` and `flows` are
   facts needed by the per-move route, not hypotheses of the paper.
2. `ShiftUniqueness` / `TurnUniqueness` docstrings: "Theorem 6.4 together with Lemma A.1".
3. `ShiftStability` / `TurnStability` / `MollifiedFlowsConverge` docstrings: say that the
   statement is convergence in measure of the time-one map in the torus metric, which is
   what the paper uses; Ambrosio's theorem gives more.
4. `main_of_ambrosio` and `main_ambrosio` docstrings: add the sentence from Q4.

## Commands

All checks used `lake env lean` on scratch files outside the repository.

- `#print axioms` on `main_of_turn`, `main_of_ambrosio`, `main_ambrosio`, `shiftUniqueness`,
  `shiftStability`, `turnUniqueness`, `turnStability`, `flowsOfFields`, `flowsDescend`,
  `movesPreserveArea`, `movesContinuousInMeasure`, `mollifyCost`.
- `#print AppendixA`.
- The `example`s listed under "Machine evidence".
- `grep -rn "sorry\|^axiom\|admit\|maxHeartbeats\|set_option\|import Bressan" Superexponential/Ambrosio/*.lean`.
