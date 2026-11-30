# Guide for editing *Superexponential mixing with shears and rotations*

This guide is for an agent continuing work on `paper/bressan.tex`, the paper by Ahmed Bou-Rabee and William (Bill) Cooperman for arXiv. It records the current state of the paper, the decisions already made, and the writing rules the authors have asked for. Read all of it before changing anything.

## Files and build

| File | Role |
| --- | --- |
| `paper/bressan.tex` | the paper (amsart, natbib with `[square]`, hyperref) |
| `paper/bressan.pdf` | the compiled paper, committed with every change |
| `paper/figures/make_figures.py` | draws every figure; run `python3 make_figures.py` in `paper/figures` |
| `paper/README.md` | short description of the paper for collaborators; keep its contents list in sync |
| `research/all-shears/RESULT.md` | an agent's results on rotations and shears in other directions (see Open items) |

Build outside Dropbox and copy the PDF back:

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -outdir=/tmp/bressan-build bressan.tex
grep -E '^!|Overfull|undefined' /tmp/bressan-build/bressan.log   # must print nothing
cp /tmp/bressan-build/bressan.pdf .
```

After each change: rebuild, check the log, copy the PDF into `paper/` (the authors read that copy), commit `paper/bressan.tex` and `paper/bressan.pdf` (and any figure files) with a short message, and push to `main`. The authors want every change committed and pushed so they can track it; leave nothing uncommitted. End commit messages with the attribution lines the session asks for. Do not run CI or the comparator; add `[skip ci]` to any commit that touches `lean/`.

Before replacing text, check that the exact old string occurs once. Python with `assert s.count(old) == 1` works well. After editing, render the changed pages (`pdftoppm -r 80 -png -f 2 -l 4 …`) and look at them.

## The paper now (7–8 pages)

1. **Introduction.**
   - Opening: the flow Φ of b, the cost ‖D_x b‖_{L¹}, the lower half A; the two mixing scales (H⁻¹ norm, and "mixes the set A up to scale ε" with fraction κ); Bressan's conjecture in words, then the unnumbered **Conjecture** (Bressan [2003, Conjecture 1]).
   - **§1.1 Superexponential mixing.** "Our main result is that Bressan's mixing conjecture is false." **Theorem 1.1** (cost M gives scale ε = e^{−cM log M}, for balls and for H⁻¹). Then the idea:
     - the two moves, displayed in **Figure 1** (`refine.pdf`, one step in one column): a **shift** moves a vertical strip up or down by s at cost 2s; a **turn** rotates a square of side ℓ by a quarter turn at cost ℓ²;
     - stripes A_h (1/h an integer, so that A_h is well defined on the torus); "To prove Theorem 1.1, it is enough to carry A to A_{ε²}";
     - the **direct attempt** (**Figure 2**, `naive.pdf`, computed exactly, n = 4): each step takes A_h to A_{h/n}; turns cost 1 and shifts cost n per step; J = 2 log(1/ε)/log n steps reach A_{ε²}; optimizing over n gives cost of order log(1/ε), Bressan's rate;
     - the **key observation**: one sequence of shifts, of total cost 2n, can replace the shifts of all J steps. We move a vertical line from t = 1 to t = 0 in small increments and shift the strip to its right down by n times each increment, so a set that stays to the right of the line while the line moves ℓ/2 moves down by nℓ/2;
     - one short paragraph on how it is used: turns move the right half of each column to the right of the line and back; **Figure 3** (`shared.pdf`, computed exactly) shows "the resulting multiscale construction"; the turns cost a constant at each step, so the total is of order n + J, and n = J gives period J^{−J}. The three stages are not in the introduction;
     - **Proposition 1.2** (pretty form: constant C, cost C(n + J), carries A to A_ε for some ε ≤ n^{−J}); "By a routine approximation argument, which we give in Appendix A, this implies Theorem 1.1."
   - **§1.2 Optimality for shifts and turns.** Each paragraph opens from Theorem 1.1: "Theorem 1.1 would fail if the cost were measured in a slightly stronger norm" (Crippa–De Lellis for Lᵖ, Hadžić–Seeger–Smart–Street for h¹, and the jump across the moving line); "The multiscale construction also needs both kinds of move" (turns only, shears only); **Theorem 1.3** (stripes form); then one sentence pointing to Proposition A.2.
   - **§1.3 Formalization**, then **Use of artificial intelligence** (two sentences, do not expand).
2. **Proof of Proposition 1.2.** A bottom-up recursion on the width of the columns, merged from my black-box version and a fresh Astra session (`research/recursive-section2-fresh/`). For each column D of width w, a sequence that turns A_w on D into A_ε: (a) width ε: one shift of [a + ε/2, 1) × T down by nε/2; (b) otherwise, for the subcolumns D_n, …, D_1: (i) the two rightmost are refined directly; (ii) exchange the right half of D_{k−1} with the left half of D_{k+1}; (iii) the sequence of D_k; (iv) exchange again and turn D_{k−1}. The **exchange** (Astra's idea) is five half turns per row of height ℓ (outer squares, middle square, outer squares) and leaves the middle column pointwise in place, so no periodicity argument is needed. The whole subcolumn sequence runs between the exchanges, so there are no quarters (the strip to the right slides n/2 times as far as the line, as the introduction now says). Figures carry as much as possible, with labels, and the text uses few formulas: **4** `recursion.pdf` ("two steps" with D_1 to D_4, magnified square = "one step", asserted), **5** `exchange.pdf` (R, P, middle column, ℓ and ℓ/2, the three rounds), **6** `finest.pdf` (a column D of width ε and the shift of everything right of its midpoint by nε/2), **7** `scales.pdf` (exact; D_{k−1}, D_k, D_{k+1}, R, P, "exchange", "sequence of D_k", "exchange, turn D_{k−1}"). Step 1: induction on the width with three properties (turns A_w into A_ε; moves nothing to the left; to the right only shifts of strips [t,1), each nε/2, nw/2 in total). Step 2: cost at most n + 23J. Checked exactly in `make_figures.py` and `research/recursive-section2-fresh/merged-check.py`.
3. **Proof of Theorem 1.3.** Ψ is any sequence carrying A to A_ε; weighted distance with vertical distances divided by 1 + L; two points y and y + (0, ε/2); Steps 1–4 (Steps 2 and 3 for any two random points, each uniform). Ends with the HSSS quarter-turn result and the open question for general flows.
4. **Appendix A, Smooth flows and the mixing scale.** Lemma A.1 (each move by a smooth flow; "This is standard; see, for example, …", then a short sketch with H = ½(x₁^{2p}+x₂^{2p})^{1/p}); proof of Theorem 1.1 (stripes of period at most ε², integration along vertical lines); Proposition A.2 (the lower bound for mixing up to scale ε; only Step 1 changes).

## Notation and naming decisions (keep them)

- ε is the target scale. h appears only as the generic period in the definition of A_h and in the step "given A_h, we convert it to A_{h/n}". Do not introduce new letters.
- n is the factor of each step, J the number of steps, ℓ a column width, R and P the right half and the strip it is swapped with (Section 2 only).
- Moves are **shifts** and **turns** (turns are quarter turns of squares only). A **swap** is a combination of half turns of squares, defined in Section 2. Do not call turns "rotations" in the definitions.
- The two constructions are "the direct attempt" (Figure 2) and "the multiscale construction" (Figure 3).
- Use Bill's notation: D_t, D_x b, Φ for the flow, Ψ for compositions. Use Bressan's definitions. Say "incompressible", not "area-preserving".
- First citation of Hadžić, Seeger, Smart and Street with all names (`\citet*`), later ones "et al." (`\citet`). Cite with `\citet`/`\citep`, also in the abstract.
- The abstract speaks of mixing ("can mix superexponentially fast") and says the result **answers a question of `\citet{bressan}`**. Never write "disprove" in the abstract. It may be slightly imprecise about rotations.
- Name a construction only after describing it ("the resulting multiscale construction").

## Writing rules from the authors

**Voice and sentences**
- Crisp and direct. One idea per sentence. Conditions and reasons first, main clause last; no afterthought tails ("…, whatever that width is").
- Use "so that" only for purpose. Vary connectives; do not chain "So … therefore …".
- No trivial statements that belittle the reader, and no pedantic details in the introduction (for example, "or to thinner stripes" was removed). Give the main idea and defer details to the proofs.
- No meta commentary about the text, its audience or its style.
- No self-coined terms or metaphors: not "parked", "waits", "rides", "escalator", "label", "the trick", "sweep" as a noun in the paper. Say what happens ("between the two swaps", "when the line reaches e + ℓ/4").
- Section titles plain ("Superexponential mixing", "Optimality for shifts and turns", "Proof of Proposition 1.2").
- Statements are pretty: no "multiple of four" or exact constants in a proposition or theorem; put them in the proof. Quantify constants ("There is a constant C with the following property.").
- Proofs use "Step k. We show that …".
- Never reprove a standard fact; cite it with a precise, checked locator (see the appendix).
- The intro opening currently follows Bill's paper in structure but not in wording; keep that distance (do not copy phrases from *Exponential mixing by shear flows*).

**Figures**
- The author's master style guide is `~/Dropbox/writing-style.md`; read it before editing prose. Its rules override the generic ones here where they conflict.
- Include a figure only if it is genuinely needed. Figures should show the moves and the idea, not notation.
- Captions: one plain sentence, no symbols, no "Left: … Middle: … Right: …" narration. The picture explains itself.
- References to figures are sparing and always active in the sentence ("the two moves displayed in Figure 1", "as Figure 1 shows", "see Figure 3"), never a bare "(Figure 2)".
- The exact figures (`naive`, `shared`, `scales`) are computed on grids and assert their end states; keep those checks when editing `make_figures.py`.

**Process**
- Discuss before structural changes. Present every suggested change as the exact **before** text and the full **after** text, usually several numbered options with a recommendation, and apply only what the authors approve.
- Write plain, idiomatic English in the active voice ("we move the line", "we shift the strip"). Avoid stiff phrasing such as "serve all widths at once" or "the shift it needs".
- The paper uses only two moves, shifts and turns. Do not describe a sequence of shifts as a "motion" or a "shear flow" in Section 1.
- Never make a decision about the paper because of the Lean formalization. Do not propose or run Lean work until the authors say the paper has converged.

## Open items

- **Abstract and rotations.** The abstract says "Among compositions of shears and rotations, this cost is optimal." The agent in `research/all-shears/RESULT.md` found that this is false if a rotation may turn an arbitrary region (four half turns of star-shaped regions mix at bounded cost). It sketches a proof of the sharp bound for rotations of **convex** regions by any angle with shears in any **two** rational directions; the case of three or more directions is open. The authors have not yet chosen between "shears and quarter turns of squares" (what is proved and formalized) and a convex-rotation statement (needs an independent check first).
- **Shifts in every direction.** The authors want shifts to move a vertical strip up or down or a horizontal strip left or right, throughout the paper. Section 3 only handles vertical shifts; the definition, Theorem 1.3, Section 3 and Proposition A.2 change together once a short proof for both directions is found (agent run in `research/two-direction-slick/`).
- **Lean.** The formalization in `lean/` still matches older forms (and Section 2 now has cost n + 23J and a different, recursive construction) (rectangle half turns in swaps, cost 2n + 15J + 3, ε-forms of the theorems, and statement numbers). It must be updated after the paper converges, not before.
- **Proposed but not applied.** Earlier suggestions for Section 1 that the authors have not accepted: stating the goal before the moves; moving "|Ω| denotes area" into the definition.
- **Before submission.** An independent referee pass (for example Sol at xhigh effort) on the final text; check the journal details of Yao–Zlatoš (JEMS 19 (2017) 1911–1948) and Elgindi–Zlatoš (Adv. Math. 356 (2019) 106807).
