# Independent formalization of the smooth rotations

Opus 5.5 xhigh produced this independent proof of the planar rectangle and square motions. The worker checked the file with Lean 4.35.0-rc2. The main repository proof uses Lean 4.32.0 and has its own checked implementation of the complete counterexample. The remaining dependencies listed in the worker’s report refer to this independent file. [Primary Lean package](../../lean/README.md)

## Worker report

The rotation segment of §"Realization and cost" is formalized in `BressanSmooth.lean`, and all of it is machine-checked. The file imports only Mathlib and is about 3.3k lines. `./check-lean BressanSmooth.lean` exits 0 with no errors or warnings. `#print axioms` on the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` or `admit` and no new axioms. Nothing was committed or pushed, and I didn't touch any other job's files.

**Conventions**
- Everything lives on the plane `ℝ × ℝ` with Lebesgue `volume`, not on the torus.
- The cost of a field `u` is `∫⁻ ofReal (entrySum (fderiv ℝ u x))`, where `entrySum` is the sum of the absolute values of the four Jacobian entries. It dominates the operator norm (`norm_le_entrySum`) and the Frobenius norm (`frobenius_le_entrySum`).
- The fields are time-independent, so the action of running one for time `T` is `T × cost`.

**Main theorems**

| Identifier | What it proves |
|---|---|
| `smooth_quarterTurn_square` (`BressanSmooth.lean:2302`) | For every δ>0 there are a field `v`, its flow `Φ` and a time `T ∈ (0,π]`. `v` is smooth, compactly supported in `(-1,1)²` and divergence-free. `Φ` is the unique solution flow; every `Φ t` is a bijection, preserves area, and fixes the complement of the square. `Φ T` is the exact counterclockwise quarter-turn, `Φ(−T)` the clockwise one and `Φ(2T)` the half-turn, each off a set of area <δ. The cost is `∫|Dv| ≤ 64`, independent of δ. |
| `smooth_halfTurn_rect` (`:2723`) | Same for the rectangle `(a,b)×(c,d)`: half-turn at a time `T ≤ 2π`, cost `≤ 16·max(b−a,d−c)²`. |
| `smooth_quarterTurn_square'` (`:2783`) | Square `(a,a+s)×(c,c+s)`: both quarter-turns at a time `T ≤ π`, cost `≤ 16 s²`. |
| `smooth_stripExchange_row` (`:2960`) | Four smooth half-turn flows (whole row, then H's new position, the gap, L's new position) whose composite endpoint equals the strip exchange off area <δ. Total cost `≤ 64·max(b−a,d−c)²`. |
| `smooth_cyclicShiftX` (`:3069`), `smooth_cyclicShiftY` (`:3231`) | The balancing cyclic shifts by three smooth half-turns. Total cost `≤ 48·max(b−a,d−c)²`, uniform in the shift. |

**Components behind them**
- **Hamiltonian:** `Hp` and `Kp` are the paper's `H_p` and `K_p`. `rotField_hamiltonian` shows the field is `(−∂_y(G∘H_p), ∂ₓ(G∘H_p))` with `G' = g`. Other facts:
  - homogeneity and fourfold symmetry (`Hp_smul`, `Hp_rot90`);
  - `|{H_p<E}| = 2E|K_p|` (`volume_Hp_lt`);
  - `|(−1,1)²∖K_p| ≤ 4/p` (`volume_square_diff_Kp_le`);
  - convexity, in the form `∂ₓₓH, ∂_yyH ≥ 0` and `2|∂ₓ∂_yH| ≤ ΔH` (`two_abs_dHxy_le`).
- **Uniform cost:** `lintegral_entrySum_fderiv_rotField_le` proves `∫|Dv| ≤ 32∫|g'|` for every `p ≥ 1` and every admissible cutoff profile `g`. An explicit profile with `∫|g'| = 2` is `integral_abs_deriv_bumpProfile`.
- **Flow:** `flow` is defined explicitly and solves the ODE (`hasDerivAt_flow`). Further properties:
  - exactness on the energy levels where `g = 1`: `flow_Tq_of_g_eq_one`, `flow_neg_Tq_of_g_eq_one`, `flow_two_Tq_of_g_eq_one`;
  - uniqueness (`eq_flow_of_hasDerivAt`), group law (`flow_add`), area preservation (`measurePreserving_flow`).
- **Affine conjugation:** `lintegral_entrySum_conjField_le` shows conjugating to a rectangle multiplies the cost by at most `max(s₁,s₂)²` (determinant times condition number).
- **Exact identities:** `halfTurns_eq_stripExchange`, `halfTurns_eq_cyclicShiftX` and `halfTurns_eq_cyclicShiftY` hold off null lines. The ideal half-turn preserves area (`measurePreserving_halfTurn`).

**Not done (remaining dependencies)**
- Moving from `ℝ²` to the torus: placing each rectangle inside a fundamental domain, or periodizing.
- Running all the rows of height `2Rρ` (or all squares of a column) at once as a sum of fields with disjoint supports, which gives the `O(Rρ)` cost per column and `O(1)` per scale.
- The smoothed odd shears with cost `≤ 2Δρ`.
- Chaining the separate flows into one smooth divergence-free field on `[0,1]`, with time flat at each junction.
- Carrying the small-area errors through the whole schedule and through the dyadic balancing. `smooth_stripExchange_row` already does this for one row, using area preservation of the ideal half-turns.
- The final cost sum and the choice of `B`.

**Integration risk:** I could only build on the installed Lean 4.35.0-rc2. The file has not been compiled against Lean 4.32. I avoided every name that is deprecated in 4.35, so nothing currently warns, but some Mathlib lemmas may have different names or argument orders in 4.32.
