"""Referee test of Lemma 5.0 in research.md (Section 5.1), the 1D maximal bounds behind Theorem 5.1.

M_T f(x) = sup_{0<r<=1/2} (1/2r) int_{x-r}^{x+r} |f|.
 (1) for J in D_k or D'_k containing x:  (1/|J|) int_J |f| <= 2 M_T f(x);
 (3) int_T M_T f <= (25/theta) ||f||_{L^{1+theta}(T)}.
Discretized on n cells (windows = odd numbers of cells centred at a cell).  Test functions include the
near-extremal power singularities |x|^{-a} with a slightly below 1/(1+theta), and spikes.
"""
import numpy as np

n = 4096
xc = (np.arange(n) + 0.5) / n


def maxfn(f):
    a = np.abs(f)
    c = np.concatenate([[0], np.cumsum(np.concatenate([a, a, a]))]) / n
    best = np.zeros(n)
    idx = np.arange(n) + n
    for k in range(0, n // 2):
        s = c[idx + k + 1] - c[idx - k]
        best = np.maximum(best, s / ((2 * k + 1) / n))
    return best


def check1(f, Mf, K=10):
    worst = 0.0
    a = np.abs(f)
    for k in range(0, K + 1):
        L = 2 ** k
        for part in ((0,) if k == 0 else (0, 1)):
            off = 0 if part == 0 else n // (2 * L)
            for m in range(L):
                i0 = (m * n // L + off)
                ids = (np.arange(i0, i0 + n // L)) % n
                avg = a[ids].mean()
                worst = max(worst, avg / Mf[ids].min())
    return worst


def lp(f, p):
    return (np.mean(np.abs(f) ** p)) ** (1 / p)


if __name__ == '__main__':
    rng = np.random.default_rng(3)
    print("Lemma 5.0 (n=%d cells)" % n)
    for theta in (1.0, 0.5, 0.2, 0.1, 0.05):
        p = 1 + theta
        worst3 = 0.0
        fams = []
        for a in (0.5 / p, 0.9 / p, 0.99 / p):
            d = np.minimum(xc, 1 - xc)
            fams.append(d ** (-a))
        spike = np.zeros(n); spike[0] = n; fams.append(spike)
        fams.append(rng.standard_normal(n) ** 3)
        for f in fams:
            Mf = maxfn(f)
            r3 = theta * Mf.mean() / lp(f, p)
            worst3 = max(worst3, r3)
        Mf = maxfn(fams[1])
        w1 = check1(fams[1], Mf)
        print(f"  theta={theta:5.2f}: max over test functions of theta*int(M f)/||f||_(1+theta) = {worst3:.3f} (claim <= 25);"
              f"  max (1/|J|)int_J|f| / M f(x) = {w1:.3f} (claim <= 2)")
