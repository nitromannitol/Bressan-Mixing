import SuperexponentialChallenge.Appendix
import SuperexponentialChallenge.Section2Defs
import SuperexponentialChallenge.AmbrosioStatements

/-!
# The statements of *Superexponential mixing with shears and rotations* checked by comparator

This file and the six files it imports, in `SuperexponentialChallenge/`, depend only on Mathlib.
They state, with `sorry` in place of the proofs, the theorems listed in
`comparator-superexponential.json`. The comparator (https://github.com/leanprover/comparator)
checks that every definition used in these statements is identical here and in the library
`Superexponential`, that the proofs in `SuperexponentialSolution.lean` use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`, and that the Lean kernel accepts them. A reader who
trusts Mathlib therefore needs to read only these seven files to know what is proved about the
paper `paper/bressan.tex`.

The definitions are copied verbatim, one file of `Superexponential/` per file:
`SuperexponentialChallenge/Statement.lean` copies `Statement.lean` (the setting and the statements
`Main` of Theorem 1.2 and `Discrete` of Proposition 1.3), `Torus.lean` copies `Torus.lean` (the
projection of the plane onto the torus), `Appendix.lean` copies `Appendix.lean` (the notions of
Lemma A.1), `Section2Defs.lean` copies `Section2/Defs.lean` (the moves and sequences of
Section 2), `AppendixFields.lean` copies `AppendixFields.lean` (the fields of the proof of Lemma
A.1) and `AmbrosioStatements.lean` copies `Ambrosio/Statements.lean` (mollification, flows, and the
cases of Ambrosio's uniqueness and stability theorems that the paper's proof of Theorem 1.2
uses). The definitions are split into files as in the library because Lean shares the
auxiliary lemmas it generates for a definition (for instance for the numeral `2 : ℝ`) with the
earlier definitions of the same file, so the copies are identical to the originals only file by
file.

The statements follow: those of Section 2 (copied from `Section2.lean`), Proposition 1.3
(`Discrete.lean`), Lemma A.1 (`AppendixProof.lean`) and Theorem 1.2 (`Main.lean`), and then
Theorem 1.2 proved the paper's way with the cases of Ambrosio's theorems it uses
(`Ambrosio/Main.lean`).
-/

/-! ## The statements of `Superexponential/Section2.lean` -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- The moves of `refine(D)` are valid: each shift moves a column of width at most one, and each
turn turns a square of side in `(0, 1]`. -/
theorem refine_valid (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    ∀ mv ∈ refine n J m a, mv.Valid := sorry

/-- **(c)_w**: `refine(D)` costs at most `(n + 23m)w`. -/
theorem totalCost_refine_le (hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m := sorry

/-- **(b)_w**, first half: `refine(D)` fixes every point to the left of `D`, that is every point
`(x, y)` with `0 < x < a`. -/
theorem refine_fixes_left (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z := sorry

/-- **(b)_w**, second half: `refine(D)` moves every point to the right of `D`, that is every point
`(x, y)` with `a + w < x < 1`, down by `nw/2`. -/
theorem refine_shifts_right (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle)) := sorry

/-- **(2.2)** (`e.exchange`), on the generic points: for `2 ≤ k ≤ n - 1`,
`swap(D_k) refine(D_k) swap(D_k)` agrees with `shift(D_{k-1}) refine(D_k)` outside the left half
of `D_{k+1}`, and with the identity on the left half of `D_{k+1}`. Here `D` has level `m + 1`, its
subcolumns `D_i` have level `m`, and the left half of `D_{k+1}` is `(x_{k+1}, x_{k+1} + ℓ/2)`. -/
theorem exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z) := sorry

/-- **(2.3)** (`e.direct`), on the generic points: the direct order
`shift(D_n) turn(D_n) refine(D_n) ⋯ shift(D_1) turn(D_1) refine(D_1)` maps a generic point of `D`
to a generic point of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. So it maps
`A_w ∩ D` to a set that agrees with `A_{h_min}` on `D`. Here `D` has level `m + 1`. -/
theorem direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) := sorry

/-- **Step 3**, on the generic points: the images of a generic point of `D` under (2.1) and
under (2.3) differ by a vertical shift by a multiple of `w/2`, which maps `A_{h_min}` to itself.
So the images of `A_w ∩ D` under (2.1) and (2.3) agree on `D`. Here `D` has level `m + 1`. -/
theorem refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 + ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle)) := sorry

/-- **(a)_w**, on the generic points: `refine(D)` maps a generic point of `D` to a generic point
of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m)) := sorry

/-- **(a)_w**: the image of `A_w ∩ D` under `refine(D)` is `A_{h_min} ∩ D`, up to a null set. -/
theorem refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0 := sorry

end Superexponential

/-! ## The statements of Proposition 1.3, Lemma A.1 and Theorem 1.2 -/

namespace Superexponential

/-- **Proposition 1.3** (`p.discrete`), proved in `Superexponential/Discrete.lean`. -/
theorem discrete : Discrete := sorry

/-- Lemma A.1 (`l.turn`), proved in `Superexponential/AppendixProof.lean`. -/
theorem movesAreFlows : MovesAreFlows := sorry

/-- Theorem 1.2 (`t.main`), proved in `Superexponential/Main.lean`. -/
theorem main : Main := sorry

end Superexponential

/-! ## Theorem 1.2 the way Appendix A proves it, and the cases of Ambrosio's theorems it uses -/

namespace Superexponential.Ambrosio

/-- Ambrosio's Theorem 6.4 for the field of a shift, together with Lemma A.1, proved in
`Superexponential/Ambrosio/Shift.lean`. -/
theorem shiftUniqueness : ShiftUniqueness := sorry

/-- Ambrosio's Theorem 6.6 for the field of a shift, under mollification, proved in
`Superexponential/Ambrosio/Shift.lean`. -/
theorem shiftStability : ShiftStability := sorry

/-- Ambrosio's Theorem 6.4 for the field of a turn, together with Lemma A.1, proved in
`Superexponential/Ambrosio/TurnUniqueMain.lean`. -/
theorem turnUniqueness : TurnUniqueness := sorry

/-- Ambrosio's Theorem 6.6 for the field of a turn, under mollification, proved in
`Superexponential/Ambrosio/TurnStabilityProof.lean`. -/
theorem turnStability : TurnStability := sorry

/-- Theorem 1.2 (`t.main`) the way Appendix A proves it, proved in
`Superexponential/Ambrosio/Main.lean`. -/
theorem main_ambrosio : Main := sorry

end Superexponential.Ambrosio
