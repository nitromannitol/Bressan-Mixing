"""Bottom-up recursion of Section 2, exactly on a grid, with real half turns."""
import numpy as np
from fractions import Fraction as Fr

def build(n, J, N):
    """Moves of Psi_J as (t, depth, seq, kind, f, cost), sorted in the order they are made."""
    out = []; seq = [0]
    cell = lambda v: (lambda q: int(q) if q.denominator == 1 else None)(Fr(v) * N)
    def add(t, depth, kind, f, cost):
        out.append((Fr(t), depth, seq[0], kind, f, Fr(cost))); seq[0] += 1
    def shift(a, b, d):                 # shift cells [a,b) down by d cells
        def f(M):
            M = M.copy(); M[a:b, :] = np.roll(M[a:b, :], -d, axis=1); return M
        return f
    def rot180(M, x0, x1, y0, y1):
        M[x0:x1, y0:y1] = M[x0:x1, y0:y1][::-1, ::-1]
    def swap(r0, w):                    # R=[r0,r0+w), gap [r0+w, r0+3w), P=[r0+3w, r0+4w); squares 2l=4w
        def f(M):
            M = M.copy(); S = 4 * w
            for y in range(0, N, S): rot180(M, r0, r0 + S, y, y + S)
            for y in range(0, N, w):
                rot180(M, r0, r0 + w, y, y + w); rot180(M, r0 + 3 * w, r0 + 4 * w, y, y + w)
            for y in range(0, N, 2 * w): rot180(M, r0 + w, r0 + 3 * w, y, y + 2 * w)
            return M
        return f
    def turn(x0, L, per):               # turn squares of side L in column [x0,x0+L); per = vertical period
        X, Y = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        def f(M):
            M = M.copy()
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert left or right, 'square not covered on one half'
                lower = (y0 % per) < per // 2
                assert left == lower, 'turn direction differs from the height rule'
                new = np.zeros_like(sq)
                if left: new[L - 1 - Y, X] = sq[X, Y]
                else: new[Y, L - 1 - X] = sq[X, Y]
                M[x0:x0 + L, y0:y0 + L] = new
            return M
        return f
    def psi(Jl, x0, w, depth):          # copy of Psi_Jl in [x0, x0+w), vertical period w
        if Jl == 0:
            for j in (7, 5, 3, 1):
                t = x0 + w * Fr(j, 8)
                add(t, depth, 'line', shift(cell(t), N, cell(n * w / 4)), 2 * n * w / 4)
            return
        l = w / n; L = cell(l)
        for k in range(n, 0, -1):
            a = x0 + (k - 1) * l
            if k >= n - 1:              # enter C_k: direct shift and turn
                add(a + l, depth, 'direct', shift(cell(a + l / 2), cell(a + l), cell(w / 2)), w)
                add(a + l, depth, 'turn', turn(cell(a), L, cell(w)), l * l * (1 / l))
            if 2 <= k <= n - 1:         # swaps of C_{k-1} while crossing C_k
                r0 = cell(a - l / 2)
                add(a + 3 * l / 4, depth, 'swap', swap(r0, cell(l / 2)), 8 * l * l / l)
                add(a + l / 4, depth, 'swap', swap(r0, cell(l / 2)), 8 * l * l / l)
                add(a + l / 4, depth, 'turn', turn(cell(a - l), L, cell(w)), l)
            psi(Jl - 1, a, l, depth + 1)
    psi(J, Fr(0), Fr(1), 0)
    out.sort(key=lambda m: (-m[0], m[1], m[2]))
    return out

if __name__ == '__main__':
    for n, J in ((4, 1), (4, 2), (4, 3), (8, 1), (8, 2)):
        N = 8 * n ** J
        X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
        M = Y < N // 2
        mv = build(n, J, N)
        for m in mv: M = m[4](M)
        per = N // n ** J
        assert np.array_equal(M, (Y % per) < per // 2), (n, J)
        cost = sum(m[5] for m in mv)
        assert cost <= 2 * n + 19 * J, cost
        print(f'n={n} J={J} N={N}: A_eps reached exactly, cost {float(cost):.4f} <= 2n+19J = {2*n+19*J}')
