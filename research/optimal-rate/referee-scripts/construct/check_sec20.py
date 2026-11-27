"""Referee check of Construct Theorem 20.1:
 (1) P_2 on Z^2 (half-plane shifts): #empty_row=5 > C_row=4, #excess_row=2 > X_row=1, ||M_row-1||+||M_col-1|| = 11 > 9.
 (2) P_R: #excess_row = R, #empty_row = 5(R-1).
 (4) P2_mir(D) on Z_N^2: #empty_row + #empty_col = 19D > 18D = 2 K_V K_H.
"""
from collections import Counter

def hp_apply(word, x, y):
    for kind, a, s in word:
        if kind == 'V' and x >= a: y += s
        elif kind == 'H' and y >= a: x += s
    return x, y

def z2_counts(word, R0=40, pad=80):
    """row/col empty+excess for half-plane word on Z^2 (window where asymptotics are translations)."""
    er = exr = 0
    for y0 in range(-R0, R0 + 1):
        xs = list(range(-R0 - pad, R0 + pad + 1))
        img = [hp_apply(word, x, y0)[0] for x in xs]
        c = Counter(img); lo, hi = img[0], img[-1]
        for x in range(lo + pad // 2, hi - pad // 2 + 1):
            m = c.get(x, 0); er += max(0, 1 - m); exr += max(0, m - 1)
    ec = exc = 0
    for x0 in range(-R0, R0 + 1):
        ys = list(range(-R0 - pad, R0 + pad + 1))
        img = [hp_apply(word, x0, y)[1] for y in ys]
        c = Counter(img); lo, hi = img[0], img[-1]
        for y in range(lo + pad // 2, hi - pad // 2 + 1):
            m = c.get(y, 0); ec += max(0, 1 - m); exc += max(0, m - 1)
    C = X = 0
    for i, (k1, a1, s1) in enumerate(word):
        if k1 != 'V': continue
        for (k2, a2, s2) in word[i + 1:]:
            if k2 == 'H':
                if s1 == s2: C += 1
                else: X += 1
    return er, exr, ec, exc, C, X

P2 = [('V', 0, -1), ('H', 0, -1), ('H', 0, -1), ('V', -1, 1), ('V', -1, 1), ('H', 1, 1)]
er, exr, ec, exc, C, X = z2_counts(P2)
print(f"P_2: empty_row={er} (claim 5) C_row={C} (4); excess_row={exr} (2) X_row={X} (1); "
      f"empty_col={ec} excess_col={exc}; ||M_row-1||+||M_col-1||={er+exr+ec+exc} (claim 11 > L_V L_H = 9)")

for R in [2, 3, 4, 5]:
    w = [('V', 0, -1)]
    for s in range(1, R): w += [('H', 2 * s, -1)] * 2
    for s in range(1, R): w += [('V', -2 * s + 1, 1)] * 2
    w += [('H', 2 * R - 1, 1)]
    er, exr, ec, exc, C, X = z2_counts(w, R0=6 * R + 10)
    print(f"P_R R={R}: excess_row={exr} (claim {R}), empty_row={er} (claim {5*(R-1)}), C_row={C} (claim {4*(R-1)}), X_row={X}")

def torus_counts(N, steps):
    """steps: list of ('V'|'H', start, end_excl, sign) interval shifts in time order on Z_N^2."""
    def mp(x, y):
        for kind, a, b, s in steps:
            if kind == 'V' and a <= x % N < b: y = (y + s) % N
            elif kind == 'H' and a <= y % N < b: x = (x + s) % N
        return x % N, y % N
    img = {(x, y): mp(x, y) for x in range(N) for y in range(N)}
    er = ec = 0
    for y0 in range(N):
        hit = Counter(img[(x, y0)][0] for x in range(N)); er += N - len(hit)
    for x0 in range(N):
        hit = Counter(img[(x0, y)][1] for y in range(N)); ec += N - len(hit)
    return er, ec

for D in [1, 2, 3]:
    W = 10 * D + 16; N = 2 * W
    st = [('V', 2 * D, W + 1 - 2 * D, -1)]
    st += [('H', 2, W - 1, -1)] * (2 * D)
    st += [('V', D, W + 1 - D, 1)] * 2
    st += [('H', 3, W - 2, 1)] * D
    er, ec = torus_counts(N, st)
    KV, KH = 3, 3 * D
    print(f"P2_mir(D={D}) N={N}: empty_row={er} (claim {11*D}), empty_col={ec} (claim {8*D}), sum={er+ec} vs 2KVKH={2*KV*KH}")
# small D=1 Z_32 variant
st = [('V', 2, 15, -1)] + [('H', 2, 15, -1)] * 2 + [('V', 1, 16, 1)] * 2 + [('H', 3, 14, 1)]
er, ec = torus_counts(32, st)
print(f"P2_mir small Z_32: empty_row={er}, empty_col={ec}, sum={er+ec} vs 2KVKH=18")
