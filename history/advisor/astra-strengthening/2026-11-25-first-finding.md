# First finding · 25 November 2026

The parallel-band theorem already gives polynomially accurate balance at the same asymptotic action. Fix any $q>0$. For every sufficiently small $\varepsilon$ one field works in every disk of every radius $r\in[\varepsilon,1/4]$, with

$$
 \left|\frac{|B_r(z)\cap X_1(A_1)|}{\pi r^2}-\frac12\right|
 \le \varepsilon^q,\qquad
 \mathcal A(b)\le C_q\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)} .
$$

**Proof.** Take $n$ to be the least multiple of four at least eight such that $h=n^{-n}\le\varepsilon^{1+q}$. Minimality and $(n-4)\log(n-4)<(1+q)\log(1/\varepsilon)$ for $n>8$ give the displayed cost from Theorem 1 with $B=J=n$. Choose symmetric-difference error $\eta=\varepsilon^{2+q}$. The primitive of the centered stripe indicator has oscillation $h/4$. Each vertical chord of a lifted disk therefore has discrepancy at most $h/4$. After integrating across its width and adding the area error, the relative discrepancy is at most $h/(2\pi r)+\eta/(\pi r^2)\le 3\varepsilon^q/(2\pi)$. The estimates hold for every center and radius in the range for the same field. This is a parameter choice in the published theorem. Bressan's Conjecture 1 fixes the minority fraction before varying $\varepsilon$, so any one $0<\kappa<1/2$ works eventually, with $\kappa'=1$ at all times.

The verbatim research request is in [brief.txt](brief.txt). [Parallel-band theorem and chord estimate](../../../history/proofs/sweeping-parallel-bands.tex) · [Bressan, §2, pp. 3–4, (2.2)–(2.3)](https://arxiv.org/abs/math/0302228)
