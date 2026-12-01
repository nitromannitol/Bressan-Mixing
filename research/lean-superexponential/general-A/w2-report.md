FINISHED

# w2 report (Columns.lean only)

Scope changed by General A: Image.lean and Discrete.lean are proved by General A, I did not touch
them. `lake env lean Superexponential/Section2/Columns.lean` shows no error and no `sorry`; the
only warning is the unused variable `hx` in the frozen statement of `swapSub_pt_of_mem`.
All 16 declarations proved with the statements unchanged: `rowBase_le`, `lt_rowBase_add`,
`rowBase_eq`, `rowBase_add_intCast_mul`, `rowBase_reflect`, `compose_quarterTurns_pt`,
`compose_quarterTurns_pt_of_not_mem`, `compose_halfTurns_pt`, `compose_halfTurns_pt_of_not_mem`,
`shiftSub_map_of_mem`, `shiftSub_map_of_not_mem`, `turnSub_fixes`, `prepare_stripes`,
`prepare_fixes`, `swapSub_pt_of_mem`, `swapSub_pt_of_not_mem`.

Helpers added (all in Columns.lean, above their uses): `compose_flatMap_of_unique`, `exists_row`,
`ha_nonneg`, `subLeft_nonneg`, `subLeft_add_le`, `exists_pt_of_mem_generic`, `pt_generic_iff`,
`fract_div_lt_half`, `fract_sub_half_lt_iff`, `fract_row_div`, `pt_row_mem_stripes_iff`,
`onGrid_rowBase`, `turn_ccw_iff`, `rows_dvd`, `turnSub_pt` (the effect of `turn(D_i)` on a point
of `D_i`, with the stripes criterion), `swapSeq` (+ `compose_swapSeq`), `refl_ne`,
`halfTurns_refl_pt`, `swapSeq_P/S/Q/R/left/right`, `swap_setup`.

Dependencies used as black boxes (statements only): Moves.lean (`pt_mem_stripes_iff`,
`pt_mem_openColumn_iff`, `Move.map_turn_pt_*`, `Move.map_shift_pt_of_not_mem`, `pt_snd_sub`,
`width_*`, `onGrid_*`, `exists_eq_pt`, `compose_eq_self`, `compose_append`, ...). No BLOCKED.
