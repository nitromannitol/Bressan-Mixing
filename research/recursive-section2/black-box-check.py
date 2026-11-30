"""Black-box recursion. Psi_0: shift [1/2,1) down by n/2. Psi_J: for k = n..1, block of C_k:
(a) k >= n-1: shift R_k down by 1/2 (of the current scale) and turn C_k;
(b) 2 <= k <= n-1: exchange R_{k-1}, P_{k-1};  (c) copy of Psi_{J-1} in C_k, whose Psi_0-shifts reach x=1;
(d) 2 <= k <= n-1: exchange again, turn C_{k-1}."""
import numpy as np
from fractions import Fraction as Fr

def build(n, J, N):
    cell = lambda v: (lambda q: int(q) if q.denominator == 1 else (_ for _ in ()).throw(ValueError(v)))(Fr(v) * N)
    out = []                                     # (kind, f, cost, tag)
    def shift(a, b, d):
        def f(M): M = M.copy(); M[a:b, :] = np.roll(M[a:b, :], -d, axis=1); return M
        return f
    def rot(M, x0, x1, y0, y1): M[x0:x1, y0:y1] = M[x0:x1, y0:y1][::-1, ::-1]
    def exch(r0, w):                             # R=[r0,r0+w), gap of width 2w, P=[r0+3w, r0+4w)
        def f(M):
            M = M.copy()
            for y in range(0, N, 4 * w): rot(M, r0, r0 + 4 * w, y, y + 4 * w)
            for y in range(0, N, w): rot(M, r0, r0 + w, y, y + w); rot(M, r0 + 3 * w, r0 + 4 * w, y, y + w)
            for y in range(0, N, 2 * w): rot(M, r0 + w, r0 + 3 * w, y, y + 2 * w)
            return M
        return f
    def turn(x0, L, per):
        X, Y = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        def f(M):
            M = M.copy()
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]; lower = (y0 % per) < per // 2
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert (left and lower) or (right and not lower), 'turn: square not as expected'
                new = np.zeros_like(sq)
                if lower: new[L - 1 - Y, X] = sq[X, Y]
                else: new[Y, L - 1 - X] = sq[X, Y]
                M[x0:x0 + L, y0:y0 + L] = new
            return M
        return f
    def psi(Jl, x0, w, tag):
        if Jl == 0:
            out.append(('base', shift(cell(x0 + w / 2), N, cell(n * w / 2)), 2 * n * w / 2, tag)); return
        l = w / n; L = cell(l)
        for k in range(n, 0, -1):
            a = x0 + (k - 1) * l
            out.append(('mark', None, 0, tag + (k, 'start')))
            if k >= n - 1:
                out.append(('direct', shift(cell(a + l / 2), cell(a + l), cell(w / 2)), w, tag))
                out.append(('turn', turn(cell(a), L, cell(w)), l, tag))
            if 2 <= k <= n - 1:
                out.append(('exch', exch(cell(a - l / 2), cell(l / 2)), 8 * l, tag))
            out.append(('mark', None, 0, tag + (k, 'copy')))
            psi(Jl - 1, a, l, tag + (k,))
            out.append(('mark', None, 0, tag + (k, 'after copy')))
            if 2 <= k <= n - 1:
                out.append(('exch', exch(cell(a - l / 2), cell(l / 2)), 8 * l, tag))
                out.append(('turn', turn(cell(a - l), L, cell(w)), l, tag))
            out.append(('mark', None, 0, tag + (k, 'end')))
    psi(J, Fr(0), Fr(1), ())
    return out

if __name__ == '__main__':
    for n, J in ((4, 1), (4, 2), (4, 3), (8, 1), (8, 2), (12, 2)):
        N = 4 * n ** J
        X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
        M = Y < N // 2
        mv = build(n, J, N)
        for m in mv:
            if m[1] is not None: M = m[1](M)
        per = N // n ** J
        ok = np.array_equal(M, (Y % per) < per // 2)
        cost = sum(m[2] for m in mv)
        print(f'n={n:2d} J={J} N={N:5d}: exact={ok}  cost={float(cost):7.3f}  bound n+19J={n+19*J}')
        assert ok and cost <= n + 19 * J
