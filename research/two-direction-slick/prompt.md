# Task: a one-page lower bound for turns with vertical and horizontal shifts

You are working in the folder `research/two-direction-slick/` of the repository `Bressan-Mixing`; the repository root is `../..`. Write only in this folder. Do not modify any other file.

## The statement

On the torus T² = R²/Z², consider three kinds of moves:

- a **turn**: a quarter turn of a square of side s ≤ 1, at any position, of cost s²;
- a **vertical shift**: a vertical strip [a,b) × (R/Z) moved up or down by a distance s, of cost 2s;
- a **horizontal shift**: a horizontal strip (R/Z) × [a,b) moved left or right by a distance s, of cost 2s.

Let A = {0 ≤ x₂ < 1/2}, and for h > 0 with 1/h an integer let A_h = {0 ≤ x₂ mod h < h/2}. Let L = log(1/ε).

**Goal.** Find a short, complete proof that there are constants c > 0 and ε₀ > 0 such that, if ε ≤ ε₀ and 1/ε is an integer, every finite sequence of these moves that carries A to A_ε costs at least c L / log L. Ideally the same proof also gives the mixing-scale version (Proposition A.2 of the paper: if the image of A is within area κ/8 of a set E with κ|B| ≤ |B∩E| ≤ (1−κ)|B| for every ball B of radius ε, then the cost is at least c(κ) L / log L).

The target is a proof of **at most one page** in the style of Section 3 of `../../paper/bressan.tex`. It must be unambiguous and complete, and an advanced undergraduate must be able to write out every detail. The rate L / log L is sharp: the construction of Section 2 of the paper attains it with vertical shifts and turns only.

## What is known

1. **Vertical shifts only.** Section 3 of `../../paper/bressan.tex` proves the bound when all shifts are vertical. It follows two points y and z = y + (0, ε/2) under the inverse moves, with the weighted distance d = max(ε, d₁, d₂/(1+L)). A vertical shift by s raises E log d by at most 4s, and a turn of side s by at most C s² (1 + log L).
2. **Why that proof fails for horizontal shifts.** For a vertical shift, the chance of an edge between y₁ and z₁ is about d₁, which summed over the scales between ε and 1 gives a factor L. The shift changes d₂ by s, which counts only s/(1+L) in d ≥ d₁, so the two factors cancel. For a horizontal shift the roles reverse: the chance of an edge between y₂ and z₂ is about d₂, which can be (1+L) d, and the change of d₁ counts fully. The same computation gives about s L² instead of s. No fixed weighting is cheap in both directions.
3. **Attempts that fail** (each checked only roughly; recheck if you build on them):
   - the unweighted distance max(ε, d₁, d₂) costs about s L for a shift in either direction;
   - the minimum or the sum of the two weightings (one downweighting d₂, the other d₁) still costs about s L in the bad direction;
   - giving each pair its own weighting, switched when a shift in the other direction moves it, fails because the number of switches is not controlled by the cost (a tiny shift moves every pair that straddles its edge);
   - Cooperman's energy ∫ |log dist(x, ∂Φ(L))| (`../../references/cooperman-shears.pdf`, Section 2) handles shears in every direction with no loss, but a single turn of a small square can raise it by O(1), since the turn creates new boundary along the edge of the square.
4. **The existing long proof for both directions.** `../../proofs/turns-and-shears-two-directions.tex` proves the bound for turns together with horizontal and vertical shears with BV profiles (Theorem 1 there; also formalized in Lean). It cuts the history of each pair into intervals in which both coordinates of the difference double, and bounds the measure of pairs that complete such an interval within a dyadic block of moves by about V·H, the product of the vertical and horizontal costs in the block (the area lemma, Section 3 there). That estimate is long; it is what a short proof must replace.
5. Background on other directions and rotations: `../all-shears/RESULT.md`.

## Leads (not checked)

- Restricted to **shifts** (step profiles with two jumps) rather than general shears, the product estimate becomes a statement about pairs that cross an edge of a vertical strip and also an edge of a horizontal strip. It might have a short geometric proof.
- A functional other than the distance between two points, for example one that combines the weighted two-point distance (good for turns and one direction) with a quantity that controls the other direction.
- Any other route, including a reduction of horizontal shifts to vertical shifts and turns whose cost is controlled.

## What to deliver

Write `RESULT.md` in this folder.

- If you find a proof: state the theorem exactly, then give the proof in at most about one page, in steps that each open with "We show that …", with no gaps and no pedantic detail (no measurability, no null sets). Then list separately every place where you are not certain, and the checks you made (independent rereading, numerical experiments, small cases).
- If you do not find one: say so plainly. Report each approach you tried, the exact place where it fails, and a computation or example that shows the failure. Report any partial result (for example, a short proof under an extra hypothesis) with its exact statement.

Do not claim more than you have proved. Numerical experiments are welcome; put their scripts in this folder.
