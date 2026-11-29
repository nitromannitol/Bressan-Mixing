# Brief: the construction described on columns with a period and a phase

Read /Users/ahmedbou-rabee/Dropbox/Curr_Projects/Bressan-Mixing/paper/bressan.tex (the paper we are writing for arXiv; audience: advanced undergraduates). Write only in this folder.

The coauthor suggests describing the construction more discretely: at every moment the torus is divided into columns, each column holds horizontal stripes with a period and a phase (vertical offset), and the construction does only three things to columns:
1. a shear adds the same phase to every column to the right of the sweeping line;
2. an exchange swaps two columns of the same width (made of half turns of rectangles);
3. quarter turns of the squares of a column turn two half-columns of period P whose phases differ by P/2 into one column of period 2P/B... [work out the exact statement: in the paper, a column of width l whose right half is out of phase by half a period of A_{Bl} becomes A_l under quarter turns, and conversely].

Task A. Rewrite Section 2 (Proposition 2.1 and its proof) in this language, as short and clear as possible: define the state (columns, periods, phases), the three operations and their costs, and prove that the sweep carries the fine stripes to A (or A to the fine stripes) by tracking periods and phases. Keep the statement of Proposition 2.1 and its cost bound 2B + 15J + 3 unchanged. Use as few symbols as possible; refer to figures where a picture says it better, and describe any new figure you would add (one sentence each).

Task B. Smoothness. The coauthor says: "smooth is just an afterthought; if you can make it BV you get smooth by approximation." Work out the shortest correct route from the discrete construction (rigid quarter turns, half turns, piecewise constant shears) to a smooth divergence-free field with the same cost up to a constant and the same mixing up to small area. For example: realize each move by the flow of a divergence-free field with D_x b a finite measure (for a turn, the Hamiltonian H = max(|x_1|,|x_2|)^2/2 on the square, whose streamlines all have the same period), then mollify, and use a stability theorem for flows. Give the exact theorem you would cite (author, year, theorem number, checked against the source), and say whether this is shorter or simpler for an undergraduate than the paper's current Lemma 3.1 (the smooth Hamiltonian with p-norms). Mark each claim [PROVED] or [HEURISTIC].

Rules: never reprove a standard fact; cite it with an exact locator you have checked. No invented names for arguments or objects. Do not change any theorem statement of the paper.

Output: DRAFT.md with Task A as LaTeX ready to replace Section 2, and Task B as a short recommendation with the proof or the citation. Keep a short NOTES.md log.
