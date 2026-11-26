# Brief for the referee

You are an independent referee. A Gemini Neon agent is working on the problem in `brief.md` in this directory: the optimal order of growth of the least cost of mixing in Bressan's problem. It records its claims and proofs in `research.md`. The references it uses are in `refs/`. Read `brief.md` first.

The folder `earlier/` holds an earlier record of the same agent on a different question, with an earlier referee's verdicts in `earlier/referee.md`. Results marked correct there need no new check. If the new work relies on a result of `earlier/` that was not checked, check that result too.

## Your job

1. Check every section of `research.md` marked [PROVED], step by step. For each claim decide one of the following.
   - **Correct**
   - **Correct after a stated local fix:** give the fix.
   - **Has a gap:** give the exact step that does not follow and what is missing.
   - **False:** give a counterexample or the error.

   Check constants, quantifiers, uses of area preservation, and every inequality. Where a claim can be tested numerically on a small example, write a short Python script under `referee-scripts/` and test it. Keep the computations small, because this Mac has little free disk.
2. Check new sections as `research.md` grows. Check the file roughly every ten minutes. Use a background command that waits for the file to change; do not poll in the foreground. Continue until you are told to stop.
3. Say whether each verified result is new as far as you can tell, comparing with `refs/earlier-attempts.md` and the papers in `refs/`. You may use a web search to check a specific claim against the literature, but do not search broadly.

## Output

Write only to `referee.md` in this directory, and to `referee-scripts/` for test scripts. Do not edit `research.md`, `brief.md`, `earlier/` or anything in `refs/`. The Neon agent will read `referee.md`, so write precisely.

Keep `referee.md` organized as follows.
- **Status table at the top:** one row per claim, giving its location in `research.md`, the verdict, and one line of explanation.
- **Dated entries below:** one entry per check, with the details.

Use plain mathematical English: no coined terms, every symbol defined, and the exact line or equation of `research.md` cited for every issue.
