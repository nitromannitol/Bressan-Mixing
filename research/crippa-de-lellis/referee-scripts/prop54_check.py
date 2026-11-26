"""Referee check of Proposition 5.4 (research.md Section 5.4): exact strip exchange by rectangle half-turns.

Uses the op lists of scripts/quadtree_exchange_test.py (passed in by path) but applies them with an independent
numpy implementation on a periodic N x N grid, checks the exchange exactly, and compares the cost with
108*sqrt(d*ell) and with the lower bound (1/10) ell (log(d/(2 ell)) + 1).  Also checks the cost formula
4*Cost(Pi_0) + Cost(Swap) against the bounds 24 s and 12 s d / H separately.
Usage: python3 -I prop54_check.py /path/to/quadtree_exchange_test.py
"""
import sys, importlib.util
import numpy as np

spec = importlib.util.spec_from_file_location("qt", sys.argv[1])
qt = importlib.util.module_from_spec(spec); spec.loader.exec_module(qt)


def apply(ops, X, Y):
    c = 0
    for (x0, y0, w, h) in ops:
        X[x0:x0 + w, y0:y0 + h] = X[x0:x0 + w, y0:y0 + h][::-1, ::-1].copy()
        Y[x0:x0 + w, y0:y0 + h] = Y[x0:x0 + w, y0:y0 + h][::-1, ::-1].copy()
        c += max(w, h) ** 2
    return c


for (a, b) in [(5, 2), (7, 2), (8, 2), (9, 2), (9, 3), (10, 2), (10, 4)]:
    N = 2 ** a; ell = 1; d = 2 ** (a - b); K = (a - b) // 2; s = 2 ** K; H = 4 ** K
    pi0 = qt.build_pack_ops(0, ell, K, N); pid = qt.build_pack_ops(d, ell, K, N)
    sw = []
    for r in range(N // H):
        qt.swap_line_h(sw, 0, d, r * H, s)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    X = X.copy(); Y = Y.copy()
    c_pi0 = sum(max(w, h) ** 2 for (_, _, w, h) in pi0) / N ** 2
    c_sw = sum(max(w, h) ** 2 for (_, _, w, h) in sw) / N ** 2
    total = apply(pi0 + pid + sw + pi0[::-1] + pid[::-1], X, Y) / N ** 2
    xs = np.arange(N)[:, None] * np.ones((1, N), int)
    expX = np.where(xs < ell, xs + d, np.where((xs >= d) & (xs < d + ell), xs - d, xs))
    errs = np.sum((X != expX) | (Y != np.arange(N)[None, :]))
    sd = np.sqrt((d / N) * (ell / N)); su = s / N
    lower = 0.1 * (ell / N) * (np.log(d / (2 * ell)) + 1)
    print(f"a={a:2d} b={b}: errors={errs}, cost={total:.5f}, cost/sqrt(d l)={total/sd:6.2f} (<=108?), "
          f"Pi0 cost/s={c_pi0/su:5.2f} (<24?), swap cost/(s d/H)={c_sw/(su*(d/N)/(H/N)):5.2f} (<=12?), lower bound={lower:.5f}")
