import SuperexponentialChallenge.Statement

-- A verbatim copy of `Superexponential/Section2/Defs.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# Section 2: the sequence `refine(D)`

This file defines the moves of Section 2 (`s.stripes`) of the paper and the sequence `refine(D)` of
the recursion (2.1) (`e.recursion`).

Fix an even `n ≥ 2` and `J ∈ ℕ`, and let `h_min = n^{-J}` (`hmin n J`). The columns of Section 2
are the columns `D = ([a, a + w] × ℝ) mod ℤ²` of width `w = n^m h_min` (`width n J m`), for a
level `m ∈ {0, …, J}`. A column of level `m + 1` with left edge `a` is cut into the `n` columns
`D_i = ([x_i, x_i + ℓ] × ℝ) mod ℤ²`, `i = 1, …, n`, of width `ℓ = w / n = n^m h_min`, where
`x_i = a + (i - 1)ℓ` (`subLeft n J m a i`). On them we use the moves

* `shift(D_i)` (`shiftSub n J m a i`), which moves the right half of `D_i` down by `w/2`;
* `turn(D_i)` (`turnSub n J m a i`), which turns each square of side `ℓ` in `D_i` with lower edge
  `y ∈ ℓℤ` by a quarter turn, counterclockwise if `y mod w < w/2` and clockwise otherwise;
* `swap(D_i)` (`swapSub n J m a i`), which turns each square of side `ℓ` with lower edge in `ℓℤ`
  by a half turn in the columns of width `ℓ` whose left edges lie at `-ℓ/2`, `ℓ/2`, `0`, `-ℓ/2`,
  `ℓ/2` from `x_i`, in this order. A half turn is two counterclockwise quarter turns.

The sequence `refine n J m a` is `refine(D)` for the column of level `m` with left edge `a`, and
`direct n J m a` is the direct order (2.3) (`e.direct`) for the column of level `m + 1` with left
edge `a`.

The torus has `1/ℓ = n^{J - m}` (`rows n J m`) rows of squares of side `ℓ`, with lower edges
`0, ℓ, …, 1 - ℓ`; we list the moves of `turn(D_i)` and of each column of `swap(D_i)` from the
bottom row to the top one. These moves have pairwise disjoint supports within a column, so the
order does not matter; it is the order of the programs `research/section2-audit-sol/check.py` and
`research/section2-symbolic-sol/check.py`.
-/

noncomputable section

open Set

namespace Superexponential

/-- The finest scale `h_min = n^{-J}`. -/
def hmin (n J : ℕ) : ℝ := 1 / (n : ℝ) ^ J

/-- The width `n^m h_min` of the columns of level `m`. The columns of Section 2 have widths
`h_min, n h_min, …, 1`, that is, levels `m = 0, 1, …, J`. -/
def width (n J m : ℕ) : ℝ := (n : ℝ) ^ m * hmin n J

/-- The number `1/ℓ = n^{J - m}` of squares of side `ℓ = n^m h_min` in a column of width `ℓ`. -/
def rows (n J m : ℕ) : ℕ := n ^ (J - m)

/-- The open column `((α, β) × ℝ) mod ℤ²`. -/
def openColumn (α β : ℝ) : Set TwoTorus := {z | ∃ t ∈ Ioo α β, (t : UnitAddCircle) = z.1}

/-- The set `G` of the points of the torus with neither coordinate in `(h/2)ℤ mod 1`. For
`h = h_min` every move of Section 2 maps `G` to itself, `G` has full measure, and all of Section 2
holds on `G` point by point. -/
def generic (h : ℝ) : Set TwoTorus :=
  {z | ∀ k : ℤ, z.1 ≠ ((k * (h / 2) : ℝ) : UnitAddCircle) ∧
    z.2 ≠ ((k * (h / 2) : ℝ) : UnitAddCircle)}

/-- The quarter turns of the `K` squares `(b, b + ℓ) × (jℓ, jℓ + ℓ)`, `j = 0, …, K - 1`, from
bottom to top; the `j`th one is counterclockwise if `ccw j` and clockwise otherwise. -/
def quarterTurns (b ℓ : ℝ) (K : ℕ) (ccw : ℕ → Bool) : List Move :=
  (List.range K).map fun j : ℕ => .turn b ((j : ℝ) * ℓ) ℓ (ccw j)

/-- The half turns of the `K` squares `(b, b + ℓ) × (jℓ, jℓ + ℓ)`, `j = 0, …, K - 1`, from bottom
to top, each made as two counterclockwise quarter turns. -/
def halfTurns (b ℓ : ℝ) (K : ℕ) : List Move :=
  (List.range K).flatMap fun j : ℕ =>
    [.turn b ((j : ℝ) * ℓ) ℓ true, .turn b ((j : ℝ) * ℓ) ℓ true]

/-- The left edge `x_i = a + (i - 1)ℓ` of the subcolumn `D_i`, `i = 1, …, n`, of the column `D` of
level `m + 1` (width `w = n^{m+1} h_min`) with left edge `a`; here `ℓ = w/n = n^m h_min`. -/
def subLeft (n J m : ℕ) (a : ℝ) (i : ℕ) : ℝ := a + ((i : ℝ) - 1) * width n J m

/-- `shift(D_i)`: the shift of the right half `([x_i + ℓ/2, x_i + ℓ] × ℝ) mod ℤ²` of `D_i` down by
`w/2`. It costs `w`. -/
def shiftSub (n J m : ℕ) (a : ℝ) (i : ℕ) : Move :=
  .shift (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m)
    (-(width n J (m + 1) / 2))

/-- `turn(D_i)`: the quarter turns of the squares of side `ℓ` in `D_i` with lower edge `y ∈ ℓℤ`,
counterclockwise if `y mod w < w/2` and clockwise otherwise. It costs `ℓ`. -/
def turnSub (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  quarterTurns (subLeft n J m a i) (width n J m) (rows n J m) fun j : ℕ =>
    decide (Int.fract ((j : ℝ) * width n J m / width n J (m + 1)) < 1 / 2)

/-- `swap(D_i)`: the half turns of the squares of side `ℓ` with lower edge in `ℓℤ` in the columns
of width `ℓ` whose left edges lie at `-ℓ/2`, `ℓ/2`, `0`, `-ℓ/2`, `ℓ/2` from `x_i`, in this order.
It costs `10ℓ`. -/
def swapSub (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  [-(1 / 2 : ℝ), 1 / 2, 0, -(1 / 2), 1 / 2].flatMap fun c =>
    halfTurns (subLeft n J m a i + c * width n J m) (width n J m) (rows n J m)

/-- `refine(D)` for the column `D = ([a, a + w] × ℝ) mod ℤ²` of level `m`, `w = n^m h_min`.

If `m = 0`, that is `w = h_min`, it is the shift of `([a + w/2, 1] × ℝ) mod ℤ²` down by `nw/2`.
Otherwise it is the recursion (2.1) (`e.recursion`):
`shift(D_n) turn(D_n) refine(D_n) shift(D_{n-1}) turn(D_{n-1})
  ∏_{k=n-1}^{2} (swap(D_k) refine(D_k) swap(D_k) turn(D_{k-1})) refine(D_1)`,
where the product concatenates the moves in order of decreasing `k`. -/
def refine (n J : ℕ) : ℕ → ℝ → List Move
  | 0, a => [.shift (a + hmin n J / 2) 1 (-(n * hmin n J / 2))]
  | m + 1, a =>
      (shiftSub n J m a n :: turnSub n J m a n) ++ refine n J m (subLeft n J m a n) ++
      (shiftSub n J m a (n - 1) :: turnSub n J m a (n - 1)) ++
      ((List.range (n - 2)).reverse.flatMap fun i =>
        swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
          swapSub n J m a (i + 2) ++ turnSub n J m a (i + 1)) ++
      refine n J m (subLeft n J m a 1)

/-- The direct order (2.3) (`e.direct`) for the column `D` of level `m + 1` with left edge `a`:
`shift(D_n) turn(D_n) refine(D_n) shift(D_{n-1}) turn(D_{n-1}) refine(D_{n-1}) ⋯
  shift(D_1) turn(D_1) refine(D_1)`. -/
def direct (n J m : ℕ) (a : ℝ) : List Move :=
  (List.range n).reverse.flatMap fun i =>
    (shiftSub n J m a (i + 1) :: turnSub n J m a (i + 1)) ++ refine n J m (subLeft n J m a (i + 1))

end Superexponential
