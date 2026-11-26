# Bressan's mixing conjecture: an illustrated article

Open [index.html](index.html) in a browser; it needs no build step and no network. The page is an encyclopedia-style article on Bressan's mixing conjecture and its disproof in [*A counterexample to Bressan's mixing conjecture*](../proofs/sweeping-parallel-bands.pdf), with interactive figures of the construction.

| File | Contents |
| --- | --- |
| `index.html`, `style.css` | The page |
| `construction.js` | The maps of Sections 2 and 3 of the first paper as exact permutations of the cells of the grid of mesh $1/512$, for $B=8$ and $J=2$, and the flow of Lemma 4 |
| `scenes.js` | The sequences of maps shown in the figures of the disproof |
| `explainer.js` | The figures: drawing, illustrative motion between exact states, and the controls; also the stirring flow, the disk of radius $\varepsilon$ and the baker's map of Sections 1, 2 and 4 |
| `check.js` | Checks of the construction and of every figure, run on the same code |
| `vendor/katex/` | KaTeX 0.16.11 (MIT license), which typesets the mathematics |

## Checks

From this folder, run `node check.js`. It checks, cell by cell on the $512\times512$ grid: that each of the 468 maps of $W$ permutes the cells and that the labels of the columns are distinct multiples of $\tau$, different from those of the shears; identity (1) in every column of both widths; Lemma 3, $W=F_{\ell_2}\circ F_{\ell_1}\circ V$ with $V$ a translation of each vertical line by a multiple of $h$; identity (2) and its inverse; Step 1 of the proof of Lemma 3; the lift by $\Delta$ in every exchange; that the point maps used for the markers agree with the cell maps at all cell centers; the claims made in each figure; and, for Lemma 4, the equal periods for $p=1,2,4,8$. If `python3` with `numpy` is available, it also compares $W$ cell by cell with the independent implementation in [`proofs/figures/construction.py`](../proofs/figures/construction.py). The page itself checks $W(A_h)=A_1$ and $W^{-1}(A_1)=A_h$ in the browser when it loads.

The checks can fail. `node check.js --break=turn` turns every square the wrong way (5 checks fail), `--break=exchange` puts $P_I$ at distance $\ell/2$ instead of $\ell$ (10 fail), and `--break=labels` gives the second exchange the label $e+\ell/2$ instead of $e+3\ell/4$ (10 fail); each exits with status 1.
