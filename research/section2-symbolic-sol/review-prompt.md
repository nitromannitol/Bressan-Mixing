# Round 2: review the authors' merged Section 2

The authors read your `section2.tex` and merged it with their own version. The merged Section 2 is now in the paper: read `\section{Proof of Proposition~\ref{p.discrete}}` in `../../paper/bressan.tex` (the PDF is `../../paper/bressan.pdf`). It takes your indexing by columns S_j(D) and your explicit turn directions, keeps the authors' four-part proof (properties (a)-(c), the exchange identity as its own step, and the comparison with the direct order), and keeps two figures.

Referee it against William Cooperman's vision in `prompt.md`: a short, symbolic section from which a reader can quickly write a program by hand that outputs the construction. Write `REVIEW.md` in this folder. Its first line must be exactly one of `VERDICT: merged is better`, `VERDICT: mine is better` or `VERDICT: about the same`. Then give:

1. Every error or gap, with its location.
2. Whether a reader can write the program from the merged text alone; if not, what is missing. Test this by writing `check_merged.py` from the merged text only and running it on several n and J.
3. At most five concrete improvements, each as the exact current text and the exact replacement text.

Write only in this folder. Do not modify the paper.
