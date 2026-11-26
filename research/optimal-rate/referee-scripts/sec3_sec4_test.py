"""Referee tests for research.md Theorem 3.3 (rational-direction shears + rectangle turns) and
Proposition 4.1 (single-scale L^1 displacement bound).  Runs in well under a minute.

Theorem 3.3 test.  Random compositions Psi of (a) shears z -> z + e G(k.z) with k primitive, e = k^perp/|k|,
G a random step function (BV, cost |k| TV(G)), and (b) half-turns of random axis-parallel rectangles.
For pairs (u,v) with |u-v| < eps we follow both points, split the time line at the union of rectangle-visit
times, and on every pure-shear segment check the key inequality of the proof:
      Delta_a / d_eps(u_{t_a}, v_{t_a})  <=  4 mu_{T_a}(J) / |J|,
with J the shifted dyadic interval of the coordinate s = k.z mod 1 chosen as in the proof, and
mu_{T_a}(J) = sum_j |k| |DG_j|(J).  We also check the integrated mixing-free bound of Theorem 3.3.

Proposition 4.1 test.  Cellular flow b = a grad^perp(sin 2pi x sin 2pi y), time-one map by RK4;
check  int min(|X(u+h)-X(u)-h|/|h|, 1) du <= 16 cost(b)  for several h.
"""
import numpy as np
from math import gcd, ceil, log, log2, pi, sqrt

rng = np.random.default_rng(11)


def tdist(P, Q):
    d = np.abs(P - Q) % 1.0
    d = np.minimum(d, 1 - d)
    return np.hypot(d[:, 0], d[:, 1])


def t1(a, b):
    d = abs(a - b) % 1.0
    return min(d, 1 - d)


# ------------------------------------------------------------------ Theorem 3.3
def make_shear(k):
    nj = int(rng.integers(1, 6))
    cuts = np.sort(rng.uniform(0, 1, nj))
    vals = rng.normal(scale=0.05, size=nj)
    vals -= 0  # step function on T: value vals[i] on [cuts[i], cuts[i+1])
    return dict(type='S', k=np.array(k, float), cuts=cuts, vals=vals)


def G_eval(sh, s):
    idx = np.searchsorted(sh['cuts'], s % 1.0, side='right') - 1  # -1 -> last interval (wraps)
    return sh['vals'][idx]


def TV_on_arc(sh, a, b):
    """|DG|((a,b)) for the open arc from a to b (going in + direction, length < 1) on T."""
    cuts, vals = sh['cuts'], sh['vals']
    L = (b - a) % 1.0
    tot = 0.0
    n = len(cuts)
    for i in range(n):
        jump = abs(vals[i] - vals[i - 1])
        if (cuts[i] - a) % 1.0 < L and (cuts[i] - a) % 1.0 > 0:
            tot += jump
    return tot


def TV_total(sh):
    v = sh['vals']
    return float(np.sum(np.abs(v - np.roll(v, 1)))) if len(v) > 1 else 0.0


def apply_shear(sh, P):
    k = sh['k']; e = np.array([-k[1], k[0]]) / np.linalg.norm(k)
    s = (P @ k) % 1.0
    return (P + np.outer(G_eval(sh, s), e)) % 1.0


def make_rect():
    w, h = rng.uniform(0.02, 0.4, 2)
    c = rng.uniform(0, 1, 2)
    return dict(type='R', c=c, w=w, h=h)


def in_rect(r, P):
    d = (P - r['c'] + 0.5) % 1.0 - 0.5
    return (np.abs(d[:, 0]) < r['w'] / 2) & (np.abs(d[:, 1]) < r['h'] / 2)


def apply_rect(r, P):
    m = in_rect(r, P)
    Q = P.copy()
    Q[m] = (2 * r['c'] - P[m]) % 1.0
    return Q, m


def choose_J(sa, sb, rt, Keps):
    """J in D_0 or D_k0 / D'_k0 containing the shortest arc between sa, sb; returns (start, length)."""
    if rt >= 0.25:
        return 0.0, 1.0
    k0 = int(np.floor(-log2(rt))) - 2
    while not (2.0 ** (-(k0 + 2)) <= rt < 2.0 ** (-(k0 + 1))):
        k0 += 1 if rt < 2.0 ** (-(k0 + 2)) else -1
    assert 1 <= k0 < Keps
    # shortest arc start a0
    d = (sb - sa) % 1.0
    a0, L = (sa, d) if d <= 0.5 else (sb, 1 - d)
    ell = 2.0 ** (-k0)
    if (a0 % ell) < ell / 2:
        st = np.floor(a0 / ell) * ell
    else:
        st = (np.floor(a0 / ell - 0.5) + 0.5) * ell
    assert (a0 - st) % 1.0 + L <= ell + 1e-12
    return st % 1.0, ell


def thm33_test(k, nmoves, eps, npairs=3000):
    moves = [make_shear(k) if rng.random() < 0.5 else make_rect() for _ in range(nmoves)]
    kv = np.array(k, float); knorm = np.linalg.norm(kv)
    Keps = ceil(log2(1 / eps))
    U = rng.uniform(0, 1, (npairs, 2))
    ang = rng.uniform(0, 2 * pi, npairs); rad = eps * np.sqrt(rng.uniform(0, 1, npairs))
    V = (U + np.column_stack([rad * np.cos(ang), rad * np.sin(ang)])) % 1.0
    # record trajectories
    trajU, trajV, visU, visV = [U], [V], [], []
    for mv in moves:
        if mv['type'] == 'S':
            U = apply_shear(mv, U); V = apply_shear(mv, V)
            visU.append(np.zeros(npairs, bool)); visV.append(np.zeros(npairs, bool))
        else:
            U, mu = apply_rect(mv, U); V, mvv = apply_rect(mv, V)
            visU.append(mu); visV.append(mvv)
        trajU.append(U); trajV.append(V)
    trajU = np.array(trajU); trajV = np.array(trajV); visU = np.array(visU); visV = np.array(visV)
    worst = 0.0
    nseg = 0
    for p in range(npairs):
        visit = np.where(visU[:, p] | visV[:, p])[0] + 1  # move index (1-based) where a visit happens
        bounds = [0] + list(visit) + [nmoves + 1]
        for a in range(len(bounds) - 1):
            ta, tb = bounds[a], bounds[a + 1]
            seg = [j for j in range(ta + 1, tb) if moves[j - 1]['type'] == 'S']
            if not seg:
                continue
            ua, va = trajU[ta, p], trajV[ta, p]
            sa, sb = (ua @ kv) % 1.0, (va @ kv) % 1.0
            dlt = t1(sa, sb)
            de = max(tdist(ua[None], va[None])[0], eps)
            Delta = abs(sum(G_eval(moves[j - 1], np.array([sa]))[0] - G_eval(moves[j - 1], np.array([sb]))[0] for j in seg))
            if Delta == 0:
                continue
            rt = max(dlt, min(knorm * eps, 0.25))
            assert rt <= knorm * de + 1e-12
            st, ell = choose_J(sa, sb, rt, Keps)
            # mu_{T_a}(J) = sum |k| |DG_j|(J), J = [st, st+ell)
            if ell >= 1:
                muJ = sum(knorm * TV_total(moves[j - 1]) for j in seg)
            else:
                muJ = sum(knorm * TV_on_arc(moves[j - 1], st - 1e-15, st + ell) for j in seg)
            ratio = (Delta / de) / (4 * muJ / ell)
            worst = max(worst, ratio); nseg += 1
    # integrated bound
    A_S = sum(knorm * TV_total(m) for m in moves if m['type'] == 'S')
    A_C = sum(8 * max(m['w'], m['h']) ** 2 for m in moves if m['type'] == 'R')
    M_C = 1 + sum(m['w'] * m['h'] for m in moves if m['type'] == 'R')
    lhs = np.mean(np.log(np.maximum(tdist(trajU[-1], trajV[-1]), eps) / np.maximum(tdist(trajU[0], trajV[0]), eps)))
    rhs = A_C + 2 * M_C * (1 + log(1 + 4 * (2 + 4 * Keps) * A_S / M_C))
    return worst, nseg, lhs, rhs


print("Theorem 3.3: pointwise segment inequality Delta/d_eps <= 4 mu(J)/|J| (ratio must be <= 1)")
for k in [(0, 1), (1, 2), (2, 3), (3, -5), (7, 4)]:
    for eps in [1e-3, 2 ** -12]:
        w, ns, lhs, rhs = thm33_test(k, 40, eps)
        print(f"   k={k}, eps={eps:.1e}: max ratio {w:.4f} over {ns} segments;  E_pi log stretch = {lhs:.3f} <= bound {rhs:.2f}")

# ------------------------------------------------------------------ Proposition 4.1
def rk4_flow(P, a, nsteps=200):
    def vel(Q):
        x, y = Q[:, 0], Q[:, 1]
        # psi = a sin(2pi x) sin(2pi y);  b = grad^perp psi = (-psi_y, psi_x)
        return np.column_stack([-a * 2 * pi * np.sin(2 * pi * x) * np.cos(2 * pi * y),
                                a * 2 * pi * np.cos(2 * pi * x) * np.sin(2 * pi * y)])
    dt = 1.0 / nsteps
    for _ in range(nsteps):
        k1 = vel(P); k2 = vel(P + dt / 2 * k1); k3 = vel(P + dt / 2 * k2); k4 = vel(P + dt * k3)
        P = P + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return P  # lifted


print("Proposition 4.1: int min(|X(u+h)-X(u)-h|/|h|,1) du <= 16 cost(b), cellular flow")
U = rng.uniform(0, 1, (40000, 2))
for a in [0.05, 0.3, 1.0]:
    # cost = int |D^2 psi|_F = a*(2pi)^2 * int sqrt(2(sin^2 sin^2 + cos^2 cos^2)) ... computed numerically
    g = (np.arange(400) + 0.5) / 400
    X, Y = np.meshgrid(g, g, indexing='ij')
    s1, c1, s2, c2 = np.sin(2 * pi * X), np.cos(2 * pi * X), np.sin(2 * pi * Y), np.cos(2 * pi * Y)
    Dfro = a * (2 * pi) ** 2 * np.sqrt(2 * (s1 * s2) ** 2 + 2 * (c1 * c2) ** 2)
    cost = Dfro.mean()
    XU = rk4_flow(U.copy(), a)
    for h in [np.array([1e-3, 0]), np.array([0.01, 0.02]), np.array([0.1, 0.0]), np.array([0.0, 0.125])]:
        XUh = rk4_flow(U + h, a)
        lhs = np.mean(np.minimum(np.linalg.norm(XUh - XU - h, axis=1) / np.linalg.norm(h), 1))
        print(f"   a={a:4.2f} cost={cost:6.3f} |h|={np.linalg.norm(h):.4f}: LHS={lhs:.4f} <= 16 cost={16*cost:.3f}  ratio {lhs/(16*cost):.4f}")
