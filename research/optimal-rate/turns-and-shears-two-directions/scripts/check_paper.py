"""Exact checks of the arguments of the paper that differ from PROOF.md.

Run with python3 scripts/check_paper.py (Python 3.8 or later).

Part A (Lemma 3, half-plane shifts): the greedy construction of the
crossing graphs with the one-sided ramp, the crossing equations (7), the
decisions and the margins (10) at parameter points outside the discarded
set, the band bounds by increments of a and b, and the surjectivity of P
by the intermediate value argument.

Part B (Proposition 2): the subdivision of a word into M steps of shear
cost at most 2 sigma / M <= epsilon, the stopping rule on step indices,
the bound 4 + 8 q on the ratio of each portion, the confined coordinate,
the dyadic blocks with their middle index strictly inside each complete
portion, and the test (4) with c = 2 for the reference point z_I and the
word W_I of the block.
"""

import random
from fractions import Fraction as Fr
from math import ceil, floor, log

random.seed(20261127)


# ---------------------------------------------------------------- Part A

def ramp(t, eta):
    return min(Fr(1), max(Fr(0), t / eta))


class PL:
    """A function v -> base + sum_k coef_k * R(sign*(v - center_k))."""

    def __init__(self, base, sign, eta):
        self.base, self.sign, self.eta, self.terms = base, sign, eta, []

    def __call__(self, v):
        return self.base + sum(c * ramp(v - p, self.eta) for c, p in self.terms)

    def kinks(self):
        return sorted({p for _, p in self.terms} | {p + self.eta for _, p in self.terms})


def crossing(F, G, eta):
    """The unique point with u = F(v) and v = G(u), F nonincreasing, G nondecreasing."""
    lo = G.base - 1 - sum(abs(c) for c, _ in G.terms)
    hi = G.base + 1 + sum(abs(c) for c, _ in G.terms)
    cand = {lo, hi} | set(F.kinks())
    fk = F.kinks()
    fk = [min(fk + [lo]) - 1] + fk + [max(fk + [hi]) + 1]
    for kv in G.kinks():
        for p, q in zip(fk, fk[1:]):
            fp, fq = F(p), F(q)
            if fp != fq and min(fp, fq) <= kv <= max(fp, fq):
                cand.add(p + (kv - fp) * (q - p) / (fq - fp))
    pts = sorted(c for c in cand if lo <= c <= hi)
    psi = lambda v: v - G(F(v))
    for p, q in zip(pts, pts[1:]):
        a, b = psi(p), psi(q)
        if a <= 0 <= b:
            v = p if a == 0 else p - a * (q - p) / (b - a)
            assert psi(v) == 0
            return F(v), v
    raise AssertionError('no crossing')


def greedy(word, eta):
    """Crossing graphs of Section 4 for a list of shifts (axis, cut, displacement)."""
    Iv = [k for k, w in enumerate(word) if w[0] == 'v']
    Ih = [k for k, w in enumerate(word) if w[0] == 'h']
    C = {(i, j): abs(word[j][2]) + (word[j][2] if j < i else 0) for i in Iv for j in Ih}
    D = {(j, i): abs(word[i][2]) - (word[i][2] if i < j else 0) for i in Iv for j in Ih}
    F = {i: PL(word[i][1], -1, eta) for i in Iv}
    G = {j: PL(word[j][1], 1, eta) for j in Ih}
    rec, last = {}, None
    while len(rec) < len(Iv) * len(Ih):
        best = None
        for i in Iv:
            for j in Ih:
                if (i, j) not in rec:
                    u, v = crossing(F[i], G[j], eta)
                    if best is None or (v, u) < best[0]:
                        best = ((v, u), i, j)
        (v0, u0), i, j = best
        assert last is None or (v0, u0) >= last, 'recorded points must increase'
        last = (v0, u0)
        rec[(i, j)] = (u0, v0)
        F[i].terms.append((-C[(i, j)], v0))
        G[j].terms.append((D[(j, i)], u0))
        for (i1, j1), (u1, v1) in rec.items():
            assert F[i1](v1) == u1 and G[j1](u1) == v1, 'recorded crossings must stay'
    return Iv, Ih, C, D, F, G, rec


def sup_quotient(f, x, kinks):
    """sup over l != 0 of |f(x+l)-f(x)|/|l| for a piecewise linear f with these kinks."""
    best = Fr(0)
    for k in kinks:
        if k != x:
            best = max(best, abs(f(k) - f(x)) / abs(k - x))
    nxt = [k for k in kinks if k > x]
    prv = [k for k in kinks if k < x]
    if nxt:
        best = max(best, abs(f(min(nxt)) - f(x)) / (min(nxt) - x))
    if prv:
        best = max(best, abs(f(x) - f(max(prv))) / (x - max(prv)))
    return best


def preimages(G, level):
    """Points u where the nondecreasing piecewise linear G takes the value level (endpoints)."""
    ks = G.kinks()
    if not ks:
        return []
    pts = [ks[0] - 1] + ks + [ks[-1] + 1]
    out = []
    for p, q in zip(pts, pts[1:]):
        gp, gq = G(p), G(q)
        if gp != gq and gp <= level <= gq:
            out.append(p + (level - gp) * (q - p) / (gq - gp))
    return out


def check_word(word, eta, samples):
    Iv, Ih, C, D, F, G, rec = greedy(word, eta)
    V = sum(abs(word[i][2]) for i in Iv)
    H = sum(abs(word[j][2]) for j in Ih)
    a = lambda u, v: sum(abs(word[i][2]) * ramp(u - F[i](v), eta) for i in Iv)
    b = lambda u, v: sum(abs(word[j][2]) * ramp(v - G[j](u), eta) for j in Ih)
    good = 0
    lo = min(w[1] for w in word) - V - H - 1
    hi = max(w[1] for w in word) + V + H + 1
    for _ in range(samples):
        u = Fr(random.randint(int(lo * 64), int(hi * 64)), 64) + Fr(1, 997)
        v = Fr(random.randint(int(lo * 64), int(hi * 64)), 64) + Fr(1, 991)
        if any(abs(u - F[i](v)) <= eta for i in Iv) or any(abs(v - G[j](u)) <= eta for j in Ih):
            continue
        if any(abs(v - p[1]) <= eta or abs(u - p[0]) <= eta for p in rec.values()):
            continue
        # kinks of b(., v) in u and of a(u, .) in v
        kb = sorted({x for j in Ih for lev in (v, v - eta) for x in preimages(G[j], lev)}
                    | {x for j in Ih for x in G[j].kinks()})
        ka = [x for i in Iv for x in F[i].kinks()]
        for i in Iv:
            for lev in (u, u - eta):  # a_i(u, v') changes where F_i(v') = u or u - eta
                ks = F[i].kinks()
                pts = [min(ks + [lo]) - 1] + ks + [max(ks + [hi]) + 1]
                for p, q in zip(pts, pts[1:]):
                    fp, fq = F[i](p), F[i](q)
                    if fp != fq and min(fp, fq) <= lev <= max(fp, fq):
                        ka.append(p + (lev - fp) * (q - p) / (fq - fp))
        if sup_quotient(lambda x: b(x, v), u, kb) >= Fr(1, 4):
            continue
        if sup_quotient(lambda y: a(u, y), v, sorted(set(ka))) >= Fr(1, 4):
            continue
        good += 1
        x, y = u + b(u, v), v - a(u, v)
        bits_a = {i: ramp(u - F[i](v), eta) for i in Iv}
        bits_b = {j: ramp(v - G[j](u), eta) for j in Ih}
        X, Y = {}, {}
        for k, (axis, cut, disp) in enumerate(word):
            if axis == 'v':
                X[k] = x
                moved = x >= cut
                assert moved == (bits_a[k] == 1), 'decision of a vertical shift'
                assert abs(u - F[k](v)) <= 2 * abs(x - cut), 'margin (10), vertical'
                y += disp if moved else 0
            else:
                Y[k] = y
                moved = y >= cut
                assert moved == (bits_b[k] == 1), 'decision of a horizontal shift'
                assert abs(v - G[k](u)) <= 2 * abs(y - cut), 'margin (10), horizontal'
                x += disp if moved else 0
        for r in (eta * Fr(11, 10), Fr(1, 2), Fr(1), Fr(5, 2)):
            band_v = sum(abs(word[i][2]) for i in Iv if abs(X[i] - word[i][1]) <= r)
            band_h = sum(abs(word[j][2]) for j in Ih if abs(Y[j] - word[j][1]) <= r)
            assert band_v <= a(u + 3 * r, v) - a(u - 3 * r, v), 'vertical band bound'
            assert band_h <= b(u, v + 3 * r) - b(u, v - 3 * r), 'horizontal band bound'
    return good, len(rec)


def surjectivity(word, eta, targets):
    """The intermediate value argument for P, in floating point."""
    Iv, Ih, C, D, F, G, rec = greedy(word, eta)
    Ff = {i: (lambda v, i=i: float(F[i](Fr(v)))) for i in Iv}
    a = lambda u, v: sum(abs(float(word[i][2])) * min(1, max(0, (u - float(F[i](Fr(v)))) / float(eta))) for i in Iv)
    b = lambda u, v: sum(abs(float(word[j][2])) * min(1, max(0, (v - float(G[j](Fr(u)))) / float(eta))) for j in Ih)

    def bisect(f, lo, hi, n=80):
        for _ in range(n):
            mid = (lo + hi) / 2
            if f(mid) < 0:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    worst = 0.0
    for (p, q) in targets:
        delta = 1e-6
        vd = lambda u: bisect(lambda v: u + b(u, v) + delta * v - p, -1e7, 1e7)
        u = bisect(lambda u: -(vd(u) - a(u, vd(u)) - q), -50.0, 50.0, 60)
        v = vd(u)
        worst = max(worst, abs(u + b(u, v) - p), abs(v - a(u, v) - q))
    return worst


def part_a():
    eta = Fr(1, 8)
    words = [
        [('v', Fr(0), Fr(1)), ('h', Fr(0), Fr(1)), ('v', Fr(3, 2), Fr(-1)), ('h', Fr(3, 2), Fr(1))],
        [('h', Fr(1, 2), Fr(-2)), ('v', Fr(0), Fr(1)), ('h', Fr(-1), Fr(1)), ('v', Fr(1), Fr(-2))],
    ]
    for _ in range(14):
        n = random.randint(2, 6)
        w = []
        for _ in range(n):
            axis = random.choice('vh')
            w.append((axis, Fr(random.randint(-6, 6), 4), Fr(random.choice([-3, -2, -1, 1, 2, 3]), 2)))
        if {x[0] for x in w} == {'v', 'h'}:
            words.append(w)
    total_good = total_pairs = 0
    for w in words:
        g, p = check_word(w, eta, 150)
        total_good += g
        total_pairs += p
    err = surjectivity(words[0], eta, [(0.3, -0.7), (2.0, 1.5), (-1.2, 0.4)])
    assert err < 1e-4, err
    print(f'Part A: {len(words)} words, {total_pairs} crossing equations (7) exact, '
          f'{total_good} parameter points with decisions, margins (10) and band bounds; '
          f'surjectivity residual {err:.1e}')


# ---------------------------------------------------------------- Part B

def frac(x):
    return x - floor(x)


class Shear:
    def __init__(self, axis, cuts, vals):
        self.axis, self.cuts, self.vals = axis, cuts, vals   # g = vals[k] on [cuts[k], cuts[k+1])

    def g(self, t):
        t = frac(t)
        k = max([k for k, c in enumerate(self.cuts) if c <= t], default=len(self.cuts) - 1)
        return self.vals[k]

    def jumps(self):
        m = len(self.cuts)
        return [(self.cuts[k], self.vals[k] - self.vals[k - 1]) for k in range(m)]

    def cost(self):
        return sum(abs(j) for _, j in self.jumps())

    def scaled(self, K):
        return Shear(self.axis, self.cuts, [v / K for v in self.vals])

    def lift(self, p):
        x, y = p
        return (x, y + self.g(x)) if self.axis == 'v' else (x + self.g(y), y)

    def unlift(self, p):
        x, y = p
        return (x, y - self.g(x)) if self.axis == 'v' else (x - self.g(y), y)

    def band(self, center, r):
        return sum(abs(j) * max(0, floor(center + r - c) - ceil(center - r - c) + 1)
                   for c, j in self.jumps())


class Turn:
    def __init__(self, x0, y0, s1, s2, kind):
        self.x0, self.y0, self.s1, self.s2, self.kind = x0, y0, s1, s2, kind

    def inside(self, p):
        X, Y = frac(p[0] - self.x0), frac(p[1] - self.y0)
        return 0 < X < self.s1 and 0 < Y < self.s2

    def apply(self, p):
        if not self.inside(p):
            return (frac(p[0]), frac(p[1]))
        X, Y = frac(p[0] - self.x0), frac(p[1] - self.y0)
        if self.kind == 'half':
            X, Y = self.s1 - X, self.s2 - Y
        elif self.kind == 'plus':
            X, Y = self.s1 - Y, X
        else:
            X, Y = Y, self.s1 - X
        return (frac(self.x0 + X), frac(self.y0 + Y))


def torus_diff(p, q):
    return tuple((b - a + Fr(1, 2)) % 1 - Fr(1, 2) for a, b in zip(p, q))


def dist2(p, q):
    d = torus_diff(p, q)
    return d[0] ** 2 + d[1] ** 2


def subdivide(word, eps):
    sigma = sum(m.cost() for m in word if isinstance(m, Shear))
    N = len(word)
    M = 1
    while M < 2 * N or 2 * sigma / M > eps:
        M *= 2
    steps = []
    for m in word:
        if isinstance(m, Shear) and m.cost() > 0:
            K = ceil(M * m.cost() / (2 * sigma))
            steps += [m.scaled(K)] * K
        else:
            steps.append(m)
    assert len(steps) <= M
    steps += [None] * (M - len(steps))
    assert all(s.cost() <= 2 * sigma / M for s in steps if isinstance(s, Shear))
    return steps, sigma, M


def Q(shear, t, jeps):
    return sum(Fr(2) ** (j - 1) * shear.band(t, Fr(1, 2 ** j)) for j in range(jeps + 1))


def run_pair(steps, z, w, eps, jeps, stats):
    M = len(steps)
    zs, ws = [z], [w]
    for s in steps:
        if isinstance(s, Shear):
            zs.append(tuple(map(frac, s.lift(zs[-1]))))
            ws.append(tuple(map(frac, s.lift(ws[-1]))))
        elif isinstance(s, Turn):
            zs.append(s.apply(zs[-1]))
            ws.append(s.apply(ws[-1]))
        else:
            zs.append(zs[-1])
            ws.append(ws[-1])
    hits = [k for k in range(1, M + 1) if isinstance(steps[k - 1], Turn)
            and (steps[k - 1].inside(zs[k - 1]) or steps[k - 1].inside(ws[k - 1]))]
    bounds = [0] + hits
    ends = [h - 1 for h in hits] + [M]
    assigned = set()
    for k0, k1 in zip(bounds, ends):
        s = k0
        while True:
            r2 = max(eps * eps, dist2(zs[s], ws[s]))
            stats['portions'] += 1
            if r2 >= Fr(1, 16):
                assert max(eps * eps, dist2(zs[k1], ws[k1])) <= 16 * r2
                break
            d = torus_diff(zs[s], ws[s])
            zl, wl = zs[s], (zs[s][0] + d[0], zs[s][1] + d[1])
            traj, diffs = [zl], [d]
            reached = [False, False]
            t = None
            for k in range(s + 1, k1 + 1):
                st = steps[k - 1]
                if isinstance(st, Shear):
                    zl, wl = st.lift(zl), st.lift(wl)
                elif isinstance(st, Turn):
                    assert not st.inside(zs[k - 1]) and not st.inside(ws[k - 1])
                traj.append(zl)
                diffs.append((wl[0] - zl[0], wl[1] - zl[1]))
                for i in (0, 1):
                    if diffs[-1][i] ** 2 >= 4 * r2:
                        reached[i] = True
                if all(reached):
                    t = k
                    break
            end = t if t is not None else k1
            q = Fr(0)
            for k in range(s + 1, end + 1):
                st = steps[k - 1]
                if isinstance(st, Shear):
                    q += Q(st, zs[k - 1][0] if st.axis == 'v' else zs[k - 1][1], jeps)
            de2 = max(eps * eps, dist2(zs[end], ws[end]))
            assert de2 <= r2 * (4 + 8 * q) ** 2, 'ratio of a portion'
            stats['logs'] += 0.5 * log(de2 / r2)
            stats['majorant'] += log(4 + 8 * q)
            conf = [i for i in (0, 1) if all(diffs[k][i] ** 2 < 4 * r2 for k in range(end - s))]
            assert conf, 'one coordinate stays below 2r before the last step'
            assert diffs[end - s][conf[0]] ** 2 <= 9 * r2, 'confined coordinate ends below 3r'
            if t is None:
                break
            stats['complete'] += 1
            assert t - s >= 2, 'a complete portion has at least two steps'
            i = 1
            while (s >> i) != ((t - 1) >> i):
                i += 1
            kb = (s >> i) << i
            tau = kb + (1 << (i - 1))
            assert s < tau < t, 'middle index strictly inside'
            assert (kb, i) not in assigned
            assigned.add((kb, i))
            zI = zs[tau]
            for k in range(tau, kb, -1):
                if isinstance(steps[k - 1], Shear):
                    zI = steps[k - 1].unlift(zI)
            p, Vb, Hb = zI, [], []
            m1 = max(abs(dd[0]) for dd in diffs)
            m2 = max(abs(dd[1]) for dd in diffs)
            assert m1 ** 2 >= 4 * r2 and m2 ** 2 >= 4 * r2
            band_v = band_h = Fr(0)
            for k in range(kb + 1, kb + (1 << i) + 1):
                st = steps[k - 1]
                if s <= k - 1 <= t:
                    assert torus_diff(p, zs[k - 1]) == (0, 0), 'reference trajectory'
                if isinstance(st, Shear):
                    if st.axis == 'v':
                        band_v += st.band(p[0], m1)
                    else:
                        band_h += st.band(p[1], m2)
                    p = st.lift(p)
            assert m2 <= 2 * band_v and m1 <= 2 * band_h, 'test (4) with c = 2 for z_I'
            s = t
            if s == k1:
                break
    return len(hits)


def part_b():
    eps = Fr(1, 64)
    jeps = 6
    words = []
    for _ in range(5):
        w = []
        for _ in range(random.randint(6, 10)):
            if random.random() < 0.75:
                axis = random.choice('vh')
                m = random.randint(1, 3)
                cuts = sorted(random.sample([Fr(k, 32) for k in range(32)], m + 1))
                vals = [Fr(random.randint(-8, 8), 64) for _ in cuts]
                w.append(Shear(axis, cuts, vals))
            else:
                s1 = Fr(random.randint(2, 10), 32)
                kind = random.choice(['half', 'plus', 'minus'])
                s2 = s1 if kind != 'half' else Fr(random.randint(2, 10), 32)
                w.append(Turn(Fr(random.randint(0, 31), 32), Fr(random.randint(0, 31), 32), s1, s2, kind))
        words.append(w)
    alt = []
    for k in range(8):
        axis = 'vh'[k % 2]
        alt.append(Shear(axis, [Fr(0), Fr(1, 2)], [Fr(0), Fr(1, 16)]))
        if k == 3:
            alt.append(Turn(Fr(1, 4), Fr(1, 8), Fr(1, 4), Fr(1, 4), 'plus'))
    words.append(alt)
    for _ in range(4):
        w = []
        for k in range(12):
            cuts = sorted(random.sample([Fr(c, 64) for c in range(64)], 4))
            vals = [Fr(random.randint(-6, 6), 128) for _ in cuts]
            w.append(Shear('vh'[k % 2], cuts, vals))
            if k % 4 == 2:
                w.append(Turn(Fr(random.randint(0, 63), 64), Fr(random.randint(0, 63), 64),
                              Fr(1, 16), Fr(1, 16), random.choice(['half', 'plus', 'minus'])))
        words.append(w)
    stats = {'portions': 0, 'complete': 0, 'logs': 0.0, 'majorant': 0.0}
    pairs = 0
    for w in words:
        steps, sigma, M = subdivide(w, eps)
        for _ in range(60):
            z = (Fr(random.randint(0, 4095), 4096), Fr(random.randint(0, 4095), 4096))
            off = (Fr(random.randint(-40, 40), 4096), Fr(random.randint(-40, 40), 4096))
            run_pair(steps, z, (frac(z[0] + off[0]), frac(z[1] + off[1])), eps, jeps, stats)
            pairs += 1
    eps2, dense = Fr(1, 128), []
    for k in range(10):
        cuts = sorted(random.sample([Fr(c, 128) for c in range(128)], 12))
        vals = [Fr(random.randint(-4, 4), 64) for _ in cuts]
        dense.append(Shear('vh'[k % 2], cuts, vals))
        if k == 5:
            dense.append(Turn(Fr(3, 8), Fr(5, 8), Fr(1, 32), Fr(1, 32), 'plus'))
    steps, sigma, M = subdivide(dense, eps2)
    for _ in range(60):  # pairs that straddle a cut of the first shear
        c = random.choice(dense[0].cuts)
        z = (c - Fr(random.randint(1, 20), 8192), Fr(random.randint(0, 8191), 8192))
        off = (Fr(random.randint(21, 40), 8192), Fr(random.randint(-20, 20), 8192))
        run_pair(steps, z, (frac(z[0] + off[0]), frac(z[1] + off[1])), eps2, 7, stats)
        pairs += 1
    words.append(dense)
    print(f"Part B: {len(words)} words, {pairs} pairs, {stats['portions']} portions, "
          f"{stats['complete']} complete portions with the test (4) at z_I; "
          f"sum of log ratios {stats['logs']:.2f} <= sum of majorants {stats['majorant']:.2f}")


if __name__ == '__main__':
    part_a()
    part_b()
