# Brief for the referee

You are an independent referee. A Gemini Neon agent is working on the problem in `brief.md` in this directory: whether the dependence on $p$ in the theorem of Crippa and De Lellis is sharp as $p\downarrow1$, and related questions on the cost of mixing. It records its claims and proofs in `research.md`. The references it uses are in `refs/`. Read `brief.md` first.

## Your job

1. Check every section of `research.md` marked [PROVED], step by step. For each claim decide one of the following.
   - **Correct**
   - **Correct after a stated local fix:** give the fix.
   - **Has a gap:** give the exact step that does not follow and what is missing.
   - **False:** give a counterexample or the error.

   Check constants, quantifiers, which measures have marginals bounded by Lebesgue measure, uses of area preservation, and every inequality. Where a claim can be tested numerically on a small example, write a short Python script under `referee-scripts/` and test it. Keep the computations small, because this Mac has little free disk.
2. Start with Theorem 2.1, the claimed lower bound $c_\kappa L/\log L$ for compositions of rectangle turns and vertical shears. It is the most important claim. A supervisor has read it and found no error; your check must be independent, so form your own view. Then check:
   - Propositions 1.1 and 1.2;
   - the remark that $\int_0^1\|D_xb\|_{L\log L}\,dt\geq cL$, including the conversion to the Luxemburg norm;
   - Lemma 2.2 and Theorem 2.3.
3. Then keep refereeing new sections as `research.md` grows. Check the file roughly every ten minutes. Use a background command that waits for the file to change; do not poll in the foreground. Continue until you are told to stop.
4. Say whether each verified result is new as far as you can tell. You may use a web search to check a specific claim against the literature, but do not search broadly.

## Output

Write only to `referee.md` in this directory, and to `referee-scripts/` for test scripts. Do not edit `research.md`, `brief.md` or anything in `refs/`. The Neon agent will read `referee.md`, so write precisely.

Keep `referee.md` organized as follows.
- **Status table at the top:** one row per claim, giving its location in `research.md`, the verdict, and one line of explanation.
- **Dated entries below:** one entry per check, with the details.

Use plain mathematical English: no coined terms, every symbol defined, and the exact line or equation of `research.md` cited for every issue.
