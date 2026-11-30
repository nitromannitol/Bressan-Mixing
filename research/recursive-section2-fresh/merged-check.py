"""Merged construction. For each column D of width w, a sequence S(D) taking A_w on D to A_eps:
width eps: one shift of [mid(D), 1) x T down by n*eps/2.
width w = n*l: subcolumns D_n..D_1; block of D_k: (k >= n-1) shift right half of D_k down by w/2, turn D_k;
(2<=k<=n-1) exchange R(D_{k-1}) <-> P = left half of D_{k+1} by Astra's three rounds (fixes D_k pointwise);
S(D_k); (2<=k<=n-1) exchange again, turn D_{k-1}. Turns put the occupied half at the bottom."""
import numpy as np
from fractions import Fraction as Fr

def run(n, J, N):
    eps = Fr(1, n ** J)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    M = [Y < N // 2]; cost = [Fr(0)]
    c = lambda v: (lambda q: (int(q) if q.denominator == 1 else (_ for _ in ()).throw(ValueError(v))))(Fr(v) * N)
    def shift(a, b, d):                  # cells [a,b) down by d cells; cost 2 * distance
        M[0] = M[0].copy(); M[0][a:b, :] = np.roll(M[0][a:b, :], -d, axis=1); cost[0] += 2 * Fr(d, N)
    def half_turns(x0, L):               # half turn of each square of side L in [x0, x0+L)
        M[0] = M[0].copy()
        for y in range(0, N, L): M[0][x0:x0 + L, y:y + L] = M[0][x0:x0 + L, y:y + L][::-1, ::-1]
        cost[0] += 2 * Fr(L, N)          # 1/L squares (in cells N/L), each 2 (L/N)^2
    def exchange(a, l):                  # R = [a - l/2, a), D = [a, a + l), P = [a + l, a + 3l/2)
        L = c(l); r = c(a - l / 2)
        for x in (r, r + L, r + L // 2, r, r + L):
            half_turns(x, L)
    def turn(x0, L):
        M[0] = M[0].copy()
        Xs, Ys = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        for y in range(0, N, L):
            sq = M[0][x0:x0 + L, y:y + L]
            left = sq[:L // 2].all() and not sq[L // 2:].any()
            right = sq[L // 2:].all() and not sq[:L // 2].any()
            assert left or right, 'square not half occupied'
            new = np.zeros_like(sq)
            if left: new[L - 1 - Ys, Xs] = sq[Xs, Ys]
            else: new[Ys, L - 1 - Xs] = sq[Xs, Ys]
            M[0][x0:x0 + L, y:y + L] = new
        cost[0] += Fr(L, N)              # 1/L squares, each (L/N)^2
    def S(a, w):                         # sequence of the column [a, a + w)
        if w == eps:
            shift(c(a + w / 2), N, c(n * w / 2)); return
        l = w / n
        for k in range(n, 0, -1):
            b = a + (k - 1) * l
            if k >= n - 1:
                shift(c(b + l / 2), c(b + l), c(w / 2)); turn(c(b), c(l))
            if 2 <= k <= n - 1: exchange(b, l)
            S(b, l)
            if 2 <= k <= n - 1:
                exchange(b, l); turn(c(b - l), c(l))
    S(Fr(0), Fr(1))
    per = c(eps)
    return np.array_equal(M[0], (Y % per) < per // 2), cost[0]

for n, J in ((4, 1), (4, 2), (4, 3), (8, 1), (8, 2), (12, 2)):
    ok, cost = run(n, J, 4 * n ** J)
    print(f'n={n:2d} J={J}: exact={ok}  cost={float(cost):7.3f}  n+23J={n+23*J}')
    assert ok and cost <= n + 23 * J
