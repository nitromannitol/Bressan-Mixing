# Brief: the shortest undergraduate-level proofs for a short paper

Repository: /Users/ahmedbou-rabee/Dropbox/Curr_Projects/Bressan-Mixing (read anything; write only in your own folder).

## The paper we want
A short paper (8 to 10 pages) on the failure of Bressan's Conjecture 1. It should be accessible to an undergraduate: no measure theory beyond area, the construction proved with pictures, one calculus lemma for smoothing, and no cited result needed to follow the proof. The authors' coauthor asked for two things: "describe the map as little as possible, just explain why the shears can be shared by all scales", and "so that it also does H^1 -> H^{-1} mixing at the same rate".

Planned content:
1. Theorem: for small eps, a smooth divergence-free flow on the torus of cost O(L/log L), L = log(1/eps), mixes the lower half at scale eps. It is deduced from the stripes statement (A_1 to A_{B^{-J}} at cost O(B+J)).
2. One scale: translate half of each column, then make quarter turns.
3. Sharing the shears across all scales, which is the key idea.
4. Smooth flows: the isochronous Hamiltonian lemma, and the cost.
5. Optimality among compositions of turns and vertical shears (horizontal shears: one sentence only).

Current proofs: proofs/sweeping-parallel-bands.tex (construction and smoothing), proofs/turns-and-shears.tex (lower bound and the exact cost 2B+15J+3 of the construction), proofs/turns-and-shears-two-directions.tex. The README summarizes them.

## Tasks
A. Find the shortest complete proof of items 1 to 4 that an undergraduate can follow. Minimize how much of the map is described; the reader should see why one family of shears serves every scale. If a different organization is shorter (for example, proving everything for compositions of turns and shears first, then one smoothing lemma), use it. Look for genuine simplifications, not rewording.
B. H^{-1}. Explore both readings:
   (a) the H^{-1} norm of 1_{X_1(A_1)} - 1/2 is at most C eps at the same cost (the notes in history/advisor/astra-strengthening/2026-11-25-attempts.md have a bound of this kind for the stripes);
   (b) the operator norm: ||f o X_1^{-1}||_{H^{-1}} <= eps ||f||_{H^1} for every mean-zero f in H^1 (a universal mixer, in the sense of Elgindi and Zlatos), at cost O(L/log L), or near it. Decide whether (b) holds for a modification of the construction, and prove it, or explain precisely what blocks it. Note that the present construction moves every point horizontally by only O(1/B), so a function of x alone stays nearly unmixed; some new ingredient is needed.
C. Find the shortest elementary proof that compositions of turns and vertical shears need cost of order L/log L to mix at scale eps (item 5).

## Rules
- Every claim must be proved or cited with an exact locator that you have checked. Never reprove a standard fact: cite it. Never invent names for arguments or objects that the literature does not name.
- Standard notation, as few symbols as possible.
- Mark each result [PROVED] or [HEURISTIC]. Report failed routes in one line each.

## Output (in your own folder)
- NOTES.md: a dated log, appended as you go.
- PROOF.md: final statements and complete proofs for A, B and C, in LaTeX-ready Markdown, with the page count you estimate for the paper. Put a one-paragraph summary at the top.
