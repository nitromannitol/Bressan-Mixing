FINISHED

# w1 report (Moves.lean, Outside.lean)

Both files: no `sorry`/`admit`/`axiom`, `lake env lean` shows no errors (only unused-variable
warnings from the given statements). No statement changed (`Move.map_turn_of_not_mem` was moved
up, before `Move.map_turn_pt_of_mem`, because the later lemmas use it; its statement is the same).

## Moves.lean: every declaration proved
Helper lemmas added (NOT in the built `.olean` of Moves, so other workers cannot use them until
General A rebuilds Moves): `coe_eq_coe_iff'` (`(↑x : UnitAddCircle) = ↑y ↔ ∃ k : ℤ, y = x + k`),
`exists_coe_eq_grid_iff`, `quarterTurn_pt` (quarter turn of `pt x y` about `pt c₁ c₂`),
`quarterTurn_quarterTurn`, `Move.map_surjective`.
`compose_surjective` is proved from the surjectivity of each single move (no inverse list).
`volume_compl_generic` uses `UnitAddCircle.measurePreserving_mk` and countability.

## Outside.lean: every declaration proved
Helpers added: `forall_mem_refine_succ` (every move of `refine (m+1) a` is one of the parts),
`mem_quarterTurns`, `mem_halfTurns`, `mem_swapSub`, `subLeft_bounds`, `subLeft_natGrid`,
predicates `Inside a W`, `PosOK a W` (+ `Inside.posOK`, `PosOK.mono`, `shiftSub_inside`,
`turnSub_inside`, `swapSub_inside`), `refine_posOK` (shape lemma), `Shifts`/`Shifts.append`/
`Shifts.flatMap`/`shifts_of_fixes`, `Inside.fix_right`, `refine_shifts_aux`, the cost lemmas
`totalCost_append`, `totalCost_cons`, `totalCost_quarterTurns`, `totalCost_halfTurns`,
`totalCost_flatMap_le`, `cost_shiftSub`, `totalCost_turnSub`, `totalCost_swapSub`.
These are in Outside.lean (not in the built module) and may be reused after a rebuild:
`totalCost_swapSub : totalCost (swapSub n J m a i) = 10 * width n J m` (n ≠ 0, m ≤ J),
`totalCost_turnSub`, `cost_shiftSub`, `swapSub_inside`, `turnSub_inside`, `shiftSub_inside`.

Nothing was hard; no BLOCKED.
