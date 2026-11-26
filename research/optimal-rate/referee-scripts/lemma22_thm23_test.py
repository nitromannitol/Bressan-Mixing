"""Referee tests of Lemma 2.2 and Theorem 2.3 in research.md (Section 2.3).

Lemma 2.2: phi = log(1/m_B), m_B(x) = sup_{0<r<=1/2} |B cap (x-r,x+r)|/(2r);  claim ||phi||_BMO(T) < 10.
  Discretized on n cells; sup over all arcs I of fint_I |phi - mean_I phi|.
Theorem 2.3: |V(B)| log^+(|V(B)|/(24|B|)) <= 14 sum |R_i|.
  (a) the recursive binary tree of the sharpness remark (B = [0,w), w = 2^-K): check every point visits B,
      and that sum D^2 = sum |R_i| = K;
  (b) random compositions (Monte Carlo).
"""
import numpy as np

rng = np.random.default_rng(1)


def mB_discrete(ind):
    n = len(ind)
    c = np.concatenate([[0], np.cumsum(np.concatenate([ind, ind, ind]))])  # 3 copies
    best = np.zeros(n)
    xs = np.arange(n) + n  # centre cell index in the middle copy
    for k in range(0, n // 2 + 1):  # window = cells x-k..x+k  (length 2k+1 cells)
        s = c[xs + k + 1] - c[xs - k]
        best = np.maximum(best, s / (2 * k + 1))
    return best


def bmo(phi):
    n = len(phi)
    p3 = np.concatenate([phi, phi])
    worst = 0.0
    for L in range(1, n + 1):
        # windows of length L starting at every position (wrap)
        idx = np.arange(n)[:, None] + np.arange(L)[None, :]
        win = p3[idx]
        m = win.mean(axis=1, keepdims=True)
        val = np.abs(win - m).mean(axis=1).max()
        worst = max(worst, val)
    return worst


def test_lemma22():
    n = 512
    print("Lemma 2.2 (discretized, n=%d cells):" % n)
    cases = {}
    ind = np.zeros(n); ind[0] = 1; cases['single cell'] = ind
    ind = np.zeros(n); ind[:3] = 1; ind[200:201] = 1; cases['two blobs'] = ind
    for t in range(3):
        ind = (rng.random(n) < 0.01).astype(float)
        if ind.sum() == 0: ind[0] = 1
        cases[f'random sparse {t}'] = ind
    # cantor-like
    ind = np.zeros(n)
    for i in range(n):
        b = np.base_repr(i, 4).zfill(5)
        if all(ch in '03' for ch in b): ind[i] = 1
    cases['cantor-like'] = ind
    for name, ind in cases.items():
        m = mB_discrete(ind)
        phi = np.log(1 / m)
        print(f"  {name:16s} |B|={ind.mean():.4f}  BMO = {bmo(phi):.3f}  (claim < 10)")


# --------------------------- Theorem 2.3
def apply_half_turn_column(P, x0, s):
    """half-turn of every square of side s tiling the column [x0,x0+s) x T (s = 1/integer)."""
    lx = (P[:, 0] - x0) % 1.0
    m = lx < s
    y0 = np.floor(P[m, 1] / s) * s
    P[m, 0] = (x0 + s - lx[m]) % 1.0
    P[m, 1] = (2 * y0 + s - P[m, 1]) % 1.0
    return P


def tree_moves(K):
    """recursive binary tree: T(k) = T(k-1), column [0,2^k w) half-turn, T(k-1); w = 2^-K."""
    w = 2.0 ** (-K)
    def T(k):
        if k == 0:
            return []
        return T(k - 1) + [(0.0, (2 ** k) * w)] + T(k - 1)
    return T(K), w


def test_tree(K, n=200000):
    moves, w = tree_moves(K)
    P = rng.random((n, 2))
    visited = P[:, 0] < w
    cost = 0.0; area = 0.0
    for (x0, s) in moves:
        P = apply_half_turn_column(P, x0, s)
        visited |= P[:, 0] < w
        cost += (1 / s) * s * s  # 1/s squares of side s, each D^2 = s^2
        area += s
    a = visited.mean()
    lhs = a * max(np.log(a / (24 * w)), 0)
    print(f"  tree K={K}: w={w:.2e}, moves={len(moves)}, sum D^2={cost:.3f}, sum|R|={area:.3f}, "
          f"|V(B)|~{a:.4f}, LHS={lhs:.3f} <= 14 sum|R| = {14*area:.3f}; LHS/sum|R| = {lhs/area:.3f}")


def test_random(n=100000, w=0.002, steps=300):
    P = rng.random((n, 2))
    visited = P[:, 0] < w
    area = 0.0
    for _ in range(steps):
        if rng.random() < 0.5:
            # random rectangle, random area-preserving map inside: half-turn or a random interval exchange in x
            x0, y0 = rng.random(2); ww = rng.uniform(0.01, 0.3); hh = rng.uniform(0.01, 0.3)
            lx = (P[:, 0] - x0) % 1.0; ly = (P[:, 1] - y0) % 1.0
            m = (lx < ww) & (ly < hh)
            P[m, 0] = (x0 + ww - lx[m]) % 1.0
            P[m, 1] = (y0 + hh - ly[m]) % 1.0
            area += ww * hh
        else:
            a = rng.random(); L = rng.uniform(0.01, 0.5); s = rng.uniform(-0.5, 0.5)
            m = ((P[:, 0] - a) % 1.0) < L
            P[m, 1] = (P[:, 1][m] + s) % 1.0
        visited |= P[:, 0] < w
    av = visited.mean()
    lhs = av * max(np.log(av / (24 * w)), 0)
    print(f"  random: w={w}, sum|R|={area:.3f}, |V(B)|~{av:.4f}, LHS={lhs:.4f} <= 14 sum|R| = {14*area:.3f}")


if __name__ == '__main__':
    test_lemma22()
    print("Theorem 2.3:")
    for K in (6, 8, 10, 12):
        test_tree(K)
    for t in range(3):
        test_random()
