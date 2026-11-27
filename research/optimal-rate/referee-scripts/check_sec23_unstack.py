# Independent check of Neon Thm 23.3(1): Spacing-4 unstacking cascade on Z_N^2.
# Rows are labelled by initial y0; #empty(row y0) = N - #{X_1(x0,y0) : x0}.
def run(L):
    N = 4 * L * (L + 2); N += (-N) % 4
    r, B = L, 2 * L
    P = {(x, y): (x, y) for x in range(N) for y in range(N)}
    def V(cols, e):
        for k, (x, y) in P.items():
            if x in cols: P[k] = (x, (y + e) % N)
    def H(rows, e):
        for k, (x, y) in P.items():
            if y in rows: P[k] = ((x + e) % N, y)
    for j in range(L): V({2 * j}, +1)
    for s in range(1, r + 1):
        rows = {y % N for y in range(4 * s - 1, 4 * r + 6)}
        for _ in range(B): H(rows, +1)
    for s in range(1, r + 1):
        cols = {x % N for x in range(s * B, (r + 1) * B)}
        for _ in range(4): V(cols, -1)
    def empties():
        img = {}
        for (x0, y0), (x, y) in P.items(): img.setdefault(y0, set()).add(x)
        return {y0: N - len(s) for y0, s in img.items()}
    e0 = empties(); H({1}, +1); e1 = empties()
    dec = sum(1 for y in e0 if e1[y] < e0[y])
    d = sum(e1.values()) - sum(e0.values())
    return N, d, dec
for L in [2, 3, 4, 5]:
    N, d, dec = run(L)
    print('L=%d N=%d: Delta_H(#empty)=%d  (claimed >= L(L+1)=%d), rows decreasing=%d' % (L, N, d, L * (L + 1), dec))
