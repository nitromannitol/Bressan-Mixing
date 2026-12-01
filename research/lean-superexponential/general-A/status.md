DONE — final commit `c480b72cd8a30b5b511b9afd913d219a9132d152` on `lean/superexp-section2` (pushed).

`lake build Superexponential` succeeds with no `sorry`, no errors and no warnings; the library
imports only Mathlib. Axiom check (`#print axioms`):

```
'Superexponential.discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same three axioms for every frozen statement of `Section2.lean` (`refine_valid`,
`totalCost_refine_le`, `refine_fixes_left`, `refine_shifts_right`, `exchange`, `direct_stripes`,
`refine_eq_direct_shift`, `refine_stripes`, `refine_image_stripes`).

# General A: status

Branch `lean/superexp-section2`, worktree `~/bressan-lean-A`. Last update: 2026-12-01 14:55.

## Committed

- `4f5b682` (General A) Definitions and statements of Section 2 (all proofs `sorry`).
- `2ea4562` (General A) `Image.refine_image_stripes` ((a)_w up to a null set) and
  `theorem discrete` (Proposition 1.3, `C = 23`), from the statements the workers were proving.
- `b2d14a4` (w2) `Columns.lean`: Figure 1 (`prepare_stripes`) and Figure 4 (`swapSub_pt_*`).
- `a063646` (w1) `Moves.lean`: the basic API.
- `c2fbf0f` (w1) `Outside.lean`: Step 1, validity, (b)_w, (c)_w, alignment, `refine` maps `D`
  into `D`.
- `55c464b` (w3) `Inside.lean`: Steps 2 and 3, (2.2), (2.3), Step 3, (a)_w on generic points.
- `c480b72` (General A) unused hypotheses marked with `_`; the build has no warnings.

Every worker file was reviewed before its commit: the statements are verbatim those of
`4f5b682` (checked by script), with no `sorry`, `admit`, `axiom` or `set_option`.

## Design

All of Section 2 is proved point by point on the set `generic h_min` of points with neither
coordinate in `(h_min/2)ℤ`, which every move maps to itself and which has full measure; (a)_w then
holds up to a null set. Points are handled through real lifts `pt x y = (x, y) mod ℤ²`.

Files (`lean/Superexponential/`):

| file | content | owner |
|---|---|---|
| `Section2/Defs.lean` | definitions (frozen) | General A, done |
| `Section2.lean` | frozen statements of Section 2, each proved by one line from the files below | General A, done |
| `Discrete.lean` | `theorem discrete : Discrete` | General A, proved (`2ea4562`) |
| `Section2/Moves.lean` | basic API: points, grid, single moves, `compose`, scales, null set | w1, done (`a063646`) |
| `Section2/Outside.lean` | Step 1: validity, (b)_w, (c)_w, alignment, `refine` maps `D` into `D` | w1, done (`c2fbf0f`) |
| `Section2/Columns.lean` | effect of `turn(D_i)`, `shift(D_i)` (Figure 1) and `swap(D_k)` (Figure 4) | w2, done (`b2d14a4`) |
| `Section2/Inside.lean` | Steps 2–3: (2.2), (2.3), Step 3, (a)_w on generic points | w3, done (`55c464b`) |
| `Section2/Image.lean` | (a)_w up to a null set | General A, proved (`2ea4562`) |

Check of the definitions: a transcription of `Defs.lean` to `ℚ` (same text, `ℝ` replaced by `ℚ`)
outputs exactly the move lists of `research/section2-symbolic-sol/check.py` for
`(n, J) = (4, 2)` (3018 moves), `(2, 3)` (106 moves) and `(6, 2)` (19142 moves).

## Statements (frozen, `lean/Superexponential/Section2.lean`)

Standing notation: `hmin n J = 1 / n^J`, `width n J m = n^m * hmin n J` (a column of level `m`),
`D = column a (a + width n J m)`, `openColumn α β = ((α, β) × ℝ) mod ℤ²`,
`generic h = {z | ∀ k : ℤ, z.1 ≠ ↑(k h/2) ∧ z.2 ≠ ↑(k h/2)}`, subcolumn left edges
`subLeft n J m a i = a + (i - 1) width n J m` of a column of level `m + 1`.

```lean
theorem refine_valid (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    ∀ mv ∈ refine n J m a, mv.Valid

/-- (c)_w -/
theorem totalCost_refine_le (hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m

/-- (b)_w, first half -/
theorem refine_fixes_left (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z

/-- (b)_w, second half -/
theorem refine_shifts_right (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle))

/-- (2.2), on generic points -/
theorem exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z)

/-- (2.3), on generic points -/
theorem direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1)))

/-- Step 3, on generic points -/
theorem refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 + ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle))

/-- (a)_w, on generic points -/
theorem refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m))

/-- (a)_w, up to a null set -/
theorem refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0

/-- Proposition 1.3, in Discrete.lean -/
theorem discrete : Discrete
```

Boundary conventions: "to the left of `D`" is `0 < x < a` (the line `x = 0` lies in the base-case
columns `[a' + w'/2, 1]`), "to the right" is `a + w < x < 1`; (a)_w, (2.2), (2.3) and Step 3 hold
exactly on `generic h_min`, and (a)_w as in the paper up to a null set.

## Workers

All three workers finished; their tmux sessions `A-w1`, `A-w2`, `A-w3` are closed.

## Blockers

None. No `QUESTION:` for the supervisor.
