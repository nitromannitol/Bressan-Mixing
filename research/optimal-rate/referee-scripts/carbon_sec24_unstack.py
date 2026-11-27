"""Referee check of Carbon Theorem 24.3(1): the final-epoch jump of the row record set.

Uses the eta -> 0 limit (exact step profiles), so every row map is piecewise a
translation; then J_rec^row(y0) = |E_sun(y0)| on each row. The four core epochs:
  V1: y += v1(x),  H1: x += h1(y),  V2: y += v2(x),  Hlast: x += hl(y).
Precursors (cost <= eta) are dropped. Checks Delta J_row >= 0.37 L^2/N^2 and
compares with L*A_V*A_H(I_last)/210.
"""
import numpy as np, sys

def run(L, nx=None, ny=None):
    N = 32 * L * L; B = 2 * L
    nx = nx or 64 * N; ny = ny or 16 * N
    ind = lambda s, a, b: ((s % 1.0) >= a) & ((s % 1.0) < b)
    def v1(x):
        t = np.zeros_like(x)
        for j in range(L): t += ind(x, (2*j+2)/N, (2*j+3)/N) / N
        mu1 = L / N**2
        return t - mu1 / (1/16) * ind(x, 9/16, 10/16)
    def ht(y):
        t = np.zeros_like(y)
        for s in range(1, L+1): t += B/N * ind(y, (4*s+7)/N, (4*L+10)/N)
        return t
    h1 = lambda y: ht(y) - ht(y - 0.25)
    def vt(x):
        t = -4/N * ind(x, 2/N, (L*B+3)/N)
        for s in range(1, L): t -= 4/N * ind(x, (s*B+2)/N, (L*B+3)/N)
        return t
    v2 = lambda x: vt(x) - vt(x - 0.25)
    hl = lambda y: ind(y, 5.25/N, 5.75/N)/N - ind(y, 0.5, 0.5 + 0.5/N)/N
    x0 = (np.arange(nx) + 0.5) / nx
    def esun(X1):  # |E_sun| on one row from the lifted x-map sampled on [0,1)
        # lift: running max over two periods to handle wrap
        ext = np.concatenate([X1 - 1, X1])
        M = np.maximum.accumulate(ext)[nx:]
        return np.mean(X1 < M - 1e-12)
    dJ = 0.0; neg = 0.0
    for y0 in (np.arange(ny) + 0.5) / ny:
        y1 = y0 + v1(x0)
        xs = x0 + h1(y1)
        y2 = y1 + v2(xs)
        xf = xs + hl(y2)
        d = esun(xf) - esun(xs)
        dJ += d / ny; neg += min(d, 0) / ny
    AV = 2*L/N + 16*L/N; AHl = 4/N
    return N, dJ, dJ * N**2 / L**2, L * AV * AHl / 210, neg

for L in [2, 3, 4]:
    N, dJ, norm, rhs, neg = run(L)
    print(f"L={L} N={N}: dJ_row={dJ:.4e}  dJ*N^2/L^2={norm:.4f} (claim >= 0.37)  "
          f"L*AV*AH/210={rhs:.4e}  ratio={dJ/rhs:.2f}  negative-row total={neg:.1e}")
