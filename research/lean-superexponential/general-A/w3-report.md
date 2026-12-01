FINISHED

# w3 report: `lean/Superexponential/Section2/Inside.lean`

`lake env lean Superexponential/Section2/Inside.lean` gives no errors and no warnings. The file has
no `sorry`, `admit` or new `axiom`, and no line is longer than 100 characters. `git diff` shows
only the four `sorry` lines removed and code added, so no statement changed.

## Declarations

- `Inside.exchange` (2.2): PROVED.
- `Inside.direct_stripes` (2.3): PROVED, via `direct_stripes_of` and `refine_stripes_aux`.
- `Inside.refine_eq_direct_shift` (Step 3): PROVED. The integer is `c₁ + (j - 1)`, from
  `refine_trace` and `directN_trace`.
- `Inside.refine_stripes` (a)_w: PROVED, as `refine_stripes_aux` by induction on the level.

## Helper lemmas (all in `namespace Inside`, above the four theorems)

- Setup: `Cfg` (a structure bundling `Even n`, `2 ≤ n`, the grid hypothesis and the fit
  hypothesis), `Gp` (coordinates of a generic point), `vs` (vertical shift by `c · w/2`),
  `exists_gp`, `vs_pt`, `vs_vs`, `vs_zero`, `vs_mem_stripes_iff`, and the `Cfg.xi_*` facts.
- Wrappers on points `pt x y` for the black boxes: `rho_fix_left`, `rho_shift_right`, `rho_in`,
  `P_fix`, `P_in`, `S_fix`, `S_in`, `T_fix`, `swap_pt`, `swap_fix`.
- Step 2: `exchange_S`, `exchange_P`, `exchange_out`, `exchange_all`.
- Direct order (2.3): `dblock`, `directN`, `land`, `dblock_fix`, `dblock_shift`, `directN_trace`.
- Recursion (2.1): `blk`, `blocks`, `refine_succ_eq`, `blk_fix`, `blk_prev`, `blk_cur`,
  `blk_right`, `blocks_shift`, `blocks_fix`, `finish_trace`, `refine_trace`.
- Stripes: `Cfg.exists_index`, `Cfg.sub_in_col`, `StripesA` (the statement of (a) for one
  column), `stripes_step`, `stripesA_zero` (the base case m = 0), `refine_stripes_aux`,
  `direct_stripes_of`.

## Things General A should know

- `Inside.refine_stripes` has the hypothesis `a + width n J m ≤ 1`, not the level `m + 1` fit
  hypothesis of the other three theorems. I proved it as `refine_stripes_aux` (induction on `m`,
  all `a`) so that `Inside.direct_stripes`, which comes earlier in the file, can use (a)_ℓ without
  a circular proof.
- `refine_stripes_aux` uses `refine_trace` and `stripes_step` directly. It does not need
  `Inside.refine_eq_direct_shift`.
- The proofs use these black boxes: `Outside.refine_fixes_left`, `Outside.refine_shifts_right`,
  `refine_mapsTo`, `refine_mem_generic_iff`, `prepare_stripes`, `prepare_fixes`, `turnSub_fixes`,
  `shiftSub_map_of_mem`, `shiftSub_map_of_not_mem`, `swapSub_pt_of_mem`,
  `swapSub_pt_of_not_mem`, and the lemmas of `Moves.lean`. Their statements were used as given, so
  the `sorry`s still in those files are inherited.
- `lake env lean` used the built versions of the imported modules, and none was reported out of
  date. I did not run `lake build`.
