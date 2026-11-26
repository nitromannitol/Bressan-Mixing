"""Referee test of Theorem 2.1 in research.md (Section 2.2).

The proof of Theorem 2.1 actually shows, for ANY finite composition
Psi = psi_N o ... o psi_1 of Type R / Type S moves and ANY measure pi on pairs
with both marginals <= Lebesgue,

  int log( d_eps(u_N,v_N) / d_eps(u_0,v_0) ) dpi
      <= int Rsum dpi + int Ssum dpi                       (identity (2.1))
      <= 10 A_R + int (F_S(u) + F_S(v)) dpi                  ((2.2), (2.3))
      <= 10 A_R + 2 M_R (1 + log(1 + 4 B_S / M_R)),          (Steps 5-6)

with M_R = 1 + sum |R_i|, B_S = (2 + 4 K_eps) A_S.  This script checks, on
(a) the composition W of refs/sweeping-parallel-bands.tex (B=8, J=2) and
(b) random compositions,
  * pointwise, for each pair: every R-step term <= sum of log^+ over the moves of that step;
  * pointwise, for each pure-shear segment: term <= log(1 + 4 mu_{T_a}(J)/|J|),
    with J containing the arc, |J| <= 4 r_a;
  * pointwise (2.3): Ssum(u,v) <= F_S(u) + F_S(v);
  * Monte Carlo: int sum_i log^+ dpi_{i-1} <= 10 A_R  (per move: <= 10 D_i^2);
  * the weak-type bound nu(Y > lambda) <= B_S / lambda for several lambda;
  * int F_S du <= M_R (1 + log(1 + 4 B_S / M_R)).
Pairs: u uniform on T^2, v = u + eps * (uniform point of the unit disk); both marginals = Lebesgue.
Parallel steps consist of disjoint rectangles; within a step they are applied sequentially (list order)
for the per-pair bookkeeping.
"""
import numpy as np
import sys

rng = np.random.default_rng(12345)


def tdist1(a, b):
    d = np.abs(a - b) % 1.0
    return np.minimum(d, 1.0 - d)


def tdist(P, Q):
    return np.hypot(tdist1(P[:, 0], Q[:, 0]), tdist1(P[:, 1], Q[:, 1]))


# ---------------------------------------------------------------- moves
# R step: list of rects (x0, y0, w, h, kind) kind in {'H','CW','CCW'}; rects in one step are disjoint.
# S step: dict with 'strips': list of (a, b, s)  meaning g = sum s * 1_{[a,b) mod 1}.

def rect_locate(P, rects):
    """index of rect containing each point (-1 if none), and local coords."""
    idx = -np.ones(len(P), dtype=int)
    dx = np.zeros(len(P)); dy = np.zeros(len(P))
    for i, (x0, y0, w, h, kind) in enumerate(rects):
        lx = (P[:, 0] - x0) % 1.0
        ly = (P[:, 1] - y0) % 1.0
        m = (lx < w) & (ly < h) & (idx < 0)
        idx[m] = i
        dx[m] = lx[m] - w / 2
        dy[m] = ly[m] - h / 2
    return idx, dx, dy


def apply_rect(P, rect, dx, dy):
    x0, y0, w, h, kind = rect
    if kind == 'H':
        ndx, ndy = -dx, -dy
    elif kind == 'CW':
        ndx, ndy = dy, -dx
    else:
        ndx, ndy = -dy, dx
    Q = np.empty_like(P)
    Q[:, 0] = (x0 + w / 2 + ndx) % 1.0
    Q[:, 1] = (y0 + h / 2 + ndy) % 1.0
    return Q


def shear_g(x, strips):
    g = np.zeros_like(x)
    for (a, b, s) in strips:
        L = (b - a) % 1.0 if (b - a) % 1.0 > 0 else 1.0
        g += s * (((x - a) % 1.0) < L)
    return g


def shear_atoms(strips):
    """atoms of Dg: dict position -> jump (merged)."""
    at = {}
    for (a, b, s) in strips:
        a1 = round(a % 1.0, 15); b1 = round(b % 1.0, 15)
        at[a1] = at.get(a1, 0.0) + s
        at[b1] = at.get(b1, 0.0) - s
    return {p: j for p, j in at.items() if abs(j) > 1e-15}


# ---------------------------------------------------------------- construction W (sweeping-parallel-bands)
def build_W(B, J):
    h = float(B) ** (-J)
    tau = h / 4
    items = []  # (label, order, step)
    nsh = int(round(1 / tau))
    for k in range(nsh):
        t = (k + 0.5) * tau
        items.append((t, 0, ('S', [(t, 1.0, B * tau)])))
    order = 1
    for j in range(1, J + 1):
        ell = B ** (j - 1) * h
        ncol = int(round(1 / ell))
        Delta = B * ell / 2
        for c in range(1, ncol + 1):
            e = c * ell
            t1 = e + ell / 4
            t2 = e + 3 * ell / 4
            # Q_I: squares [e-ell,e) x [k ell,(k+1) ell); in A_{B ell} iff (k ell mod B ell) < B ell / 2
            sq = []
            for k in range(ncol):
                y0 = k * ell
                inA = ((y0 % (B * ell)) < (B * ell / 2) - 1e-12)
                sq.append((e - ell, y0, ell, ell, 'CW' if inA else 'CCW'))
            items.append((t1, order, ('R', sq))); order += 1
            if e <= 1 - 2 * ell + 1e-12:
                for lab in (t1, t2):
                    big, ends, gap = [], [], []
                    for k in range(ncol):
                        y0 = k * ell
                        big.append(((e - ell / 2) % 1.0, y0, 2 * ell, ell, 'H'))
                        ends.append(((e - ell / 2) % 1.0, y0, ell / 2, ell, 'H'))
                        ends.append(((e + ell) % 1.0, y0, ell / 2, ell, 'H'))
                        gap.append((e % 1.0, y0, ell, ell, 'H'))
                    items.append((lab, order, ('R', big))); order += 1
                    items.append((lab, order, ('R', ends + gap))); order += 1
            else:
                items.append((t1, order, ('S', [((e - ell / 2) % 1.0, e % 1.0 if e < 1 else 1.0, Delta)])))
                order += 1
    items.sort(key=lambda z: (z[0], z[1]))
    return [it[2] for it in items], h


# ---------------------------------------------------------------- random compositions
def build_random(nsteps, rng, pR=0.5, maxside=0.4, nstrip=3, maxshift=0.05):
    steps = []
    for _ in range(nsteps):
        if rng.random() < pR:
            w = rng.uniform(0.005, maxside)
            if rng.random() < 0.4:
                h = w; kind = rng.choice(['H', 'CW', 'CCW'])
            else:
                h = rng.uniform(0.005, maxside); kind = 'H'
            steps.append(('R', [(rng.random(), rng.random(), w, h, kind)]))
        else:
            strips = []
            for _ in range(rng.integers(1, nstrip + 1)):
                a = rng.random(); L = rng.uniform(0.001, 0.6)
                strips.append((a, (a + L) % 1.0, rng.uniform(-maxshift, maxshift)))
            steps.append(('S', strips))
    return steps


# ---------------------------------------------------------------- dyadic structure
class Dyadic:
    def __init__(self, steps, K):
        self.K = K
        N = len(steps)
        self.N = N
        # W[(k,part)] array (N+1, 2^k) cumulative |Dg| mass
        self.W = {}
        for k in range(K + 1):
            for part in ((0,) if k == 0 else (0, 1)):
                self.W[(k, part)] = np.zeros((N + 1, 2 ** k))
        AS = 0.0
        for t, st in enumerate(steps, start=1):
            for key in self.W:
                self.W[key][t] = self.W[key][t - 1]
            if st[0] == 'S':
                at = shear_atoms(st[1])
                for p, jmp in at.items():
                    AS += abs(jmp)
                    for (k, part), arr in self.W.items():
                        arr[t, self.index(k, part, np.array([p]))[0]] += abs(jmp)
        self.AS = AS

    @staticmethod
    def index(k, part, x):
        if k == 0:
            return np.zeros(len(x), dtype=int)
        if part == 0:
            return np.floor((x % 1.0) * 2 ** k).astype(int) % (2 ** k)
        return np.floor(((x - 2.0 ** (-k - 1)) % 1.0) * 2 ** k).astype(int) % (2 ** k)

    def mu(self, k, part, idx, a, b):
        """mu over steps a+1..b of interval (k,part,idx); a,b arrays."""
        arr = self.W[(k, part)]
        return arr[b, idx] - arr[a, idx]

    def Y(self, x, a, bm1):
        """max over k, J containing x of mu_{a+1..bm1}(J)/|J|."""
        best = np.zeros(len(x))
        for (k, part) in self.W:
            idx = self.index(k, part, x)
            val = self.mu(k, part, idx, a, bm1) * (2.0 ** k)
            best = np.maximum(best, val)
        return best

    def pick_J(self, xa, xb, eps):
        """the J of Step 4: returns (k, part, idx, length) per pair; also verifies containment."""
        d = tdist1(xa, xb)
        r = np.maximum(d, eps)
        n = len(xa)
        kk = np.zeros(n, dtype=int); pp = np.zeros(n, dtype=int); ii = np.zeros(n, dtype=int)
        small = r < 0.25
        # k with 2^{-(k+2)} <= r < 2^{-(k+1)}
        k = np.floor(-np.log2(r[small])).astype(int) - 1
        # guard floating issues
        k = np.where(2.0 ** (-(k + 2)) > r[small], k + 1, k)
        k = np.where(r[small] >= 2.0 ** (-(k + 1)), k - 1, k)
        kk[small] = k
        # a0 = left endpoint of the shortest arc
        fwd = ((xb - xa) % 1.0) <= 0.5
        a0 = np.where(fwd, xa, xb)
        sub = a0[small]
        mod = sub % (2.0 ** (-k))
        part = (mod >= 2.0 ** (-(k + 1))).astype(int)
        pp[small] = part
        idx0 = np.floor((sub % 1.0) * 2.0 ** k).astype(int) % (2 ** k)
        idx1 = np.floor(((sub - 2.0 ** (-k - 1)) % 1.0) * 2.0 ** k).astype(int) % (2 ** k)
        ii[small] = np.where(part == 0, idx0, idx1)
        length = np.where(small, 2.0 ** (-kk.astype(float)), 1.0)
        # containment check: both endpoints in J and arc length <= |J| - offset
        ok = np.ones(n, dtype=bool)
        if small.any():
            ks = kk[small]; ps = pp[small]
            for xx in (xa[small], xb[small]):
                ia = np.where(ps == 0,
                              np.floor((xx % 1.0) * 2.0 ** ks).astype(int) % (2 ** ks),
                              np.floor(((xx - 2.0 ** (-ks - 1)) % 1.0) * 2.0 ** ks).astype(int) % (2 ** ks))
                ok[np.where(small)[0]] &= (ia == ii[small])
            ok[np.where(small)[0]] &= (ks <= self.K)
        assert np.all(length <= 4 * r + 1e-12), "|J| <= 4 r_a violated"
        return kk, pp, ii, length, ok, r


# ---------------------------------------------------------------- per-point segments
def point_segments(steps, P0):
    """Return list of (point_id, x_r, a, b) and per-point visit count, final positions."""
    P = P0.copy()
    n = len(P)
    a = np.zeros(n, dtype=int)
    x = P[:, 0].copy()
    segs = []
    m = np.zeros(n, dtype=int)
    for t, st in enumerate(steps, start=1):
        if st[0] == 'R':
            idx, dx, dy = rect_locate(P, st[1])
            hit = idx >= 0
            if hit.any():
                ids = np.where(hit)[0]
                segs.append(np.stack([ids, x[ids], a[ids], np.full(len(ids), t)], axis=1))
                for i, rect in enumerate(st[1]):
                    mm = idx == i
                    if mm.any():
                        P[mm] = apply_rect(P[mm], rect, dx[mm], dy[mm])
                a[ids] = t
                x[ids] = P[ids, 0]
                m[ids] += 1
        else:
            P[:, 1] = (P[:, 1] + shear_g(P[:, 0], st[1])) % 1.0
    N = len(steps)
    ids = np.arange(n)
    segs.append(np.stack([ids, x, a, np.full(n, N + 1)], axis=1))
    S = np.concatenate(segs, axis=0)
    return S, m, P


def FS_and_weak(steps, dy, n, rng, lams):
    P0 = rng.random((n, 2))
    S, m, PN = point_segments(steps, P0)
    ids = S[:, 0].astype(int); x = S[:, 1]; a = S[:, 2].astype(int); b = S[:, 3].astype(int)
    Y = dy.Y(x, a, b - 1)
    FS = np.bincount(ids, weights=np.log1p(4 * Y), minlength=n)
    nuP = len(S) / n
    BS = (2 + 4 * dy.K) * dy.AS
    weak = [(lam, np.sum(Y > lam) / n, BS / lam) for lam in lams]
    return FS, nuP, BS, weak, P0, PN


# ---------------------------------------------------------------- pair tracking
def pair_test(steps, dy, n, eps, rng):
    U = rng.random((n, 2))
    ang = rng.random(n) * 2 * np.pi; rad = eps * np.sqrt(rng.random(n))
    V = U + np.stack([rad * np.cos(ang), rad * np.sin(ang)], axis=1)
    V %= 1.0
    U0, V0 = U.copy(), V.copy()
    dE0 = np.maximum(tdist(U, V), eps)
    seg_start = np.zeros(n, dtype=int)          # t_a
    dstart = dE0.copy()                          # d_eps at t_a
    xa = U[:, 0].copy(); xb = V[:, 0].copy()
    Rsum = np.zeros(n); Ssum = np.zeros(n); Rplus = np.zeros(n)
    bad_R = 0; bad_S = 0; bad_J = 0; maxviolS = -np.inf; maxviolR = -np.inf
    for t, st in enumerate(steps, start=1):
        if st[0] == 'S':
            g = st[1]
            U[:, 1] = (U[:, 1] + shear_g(U[:, 0], g)) % 1.0
            V[:, 1] = (V[:, 1] + shear_g(V[:, 0], g)) % 1.0
            continue
        rects = st[1]
        iu, dxu, dyu = rect_locate(U, rects)
        iv, dxv, dyv = rect_locate(V, rects)
        hit = (iu >= 0) | (iv >= 0)
        if not hit.any():
            continue
        h_ = np.where(hit)[0]
        # close shear segment for hit pairs: steps seg_start+1 .. t-1
        dnow = np.maximum(tdist(U[h_], V[h_]), eps)
        term = np.log(dnow / dstart[h_])
        Ssum[h_] += term
        kk, pp, ii, length, ok, r = dy.pick_J(xa[h_], xb[h_], eps)
        bad_J += np.sum(~ok)
        mu = np.zeros(len(h_))
        for key in dy.W:
            sel = (kk == key[0]) & (pp == key[1])
            if sel.any():
                mu[sel] = dy.mu(key[0], key[1], ii[sel], seg_start[h_][sel], np.full(sel.sum(), t - 1))
        bound = np.log1p(4 * mu / length)
        same = tdist1(xa[h_], xb[h_]) == 0
        bound = np.where(same, 0.0, bound)
        viol = term - bound
        bad_S += np.sum(viol > 1e-9)
        maxviolS = max(maxviolS, viol.max())
        # apply rect moves sequentially: u's rect then v's rect in list order
        Uh, Vh = U[h_].copy(), V[h_].copy()
        iuh, ivh = iu[h_], iv[h_]
        d_before = tdist(Uh, Vh)
        lp = np.zeros(len(h_))
        # same rect: apply simultaneously
        both = (iuh == ivh) & (iuh >= 0)
        order_u_first = np.where(iuh < 0, False, np.where(ivh < 0, True, iuh <= ivh))
        Unew, Vnew = Uh.copy(), Vh.copy()
        for i, rect in enumerate(rects):
            mu_ = iuh == i
            if mu_.any():
                Unew[mu_] = apply_rect(Uh[mu_], rect, dxu[h_][mu_], dyu[h_][mu_])
            mv_ = ivh == i
            if mv_.any():
                Vnew[mv_] = apply_rect(Vh[mv_], rect, dxv[h_][mv_], dyv[h_][mv_])
        # intermediate configuration for sequential application
        mid_u = np.where(order_u_first[:, None], Unew, Uh)
        mid_v = np.where(order_u_first[:, None], Vh, Vnew)
        mid_u = np.where(both[:, None], Unew, mid_u); mid_v = np.where(both[:, None], Vnew, mid_v)
        d_mid = tdist(mid_u, mid_v); d_after = tdist(Unew, Vnew)
        lp = np.maximum(np.log(d_mid / d_before), 0) + np.maximum(np.log(d_after / d_mid), 0)
        Rplus[h_] += lp
        dEb = np.maximum(d_before, eps); dEa = np.maximum(d_after, eps)
        rterm = np.log(dEa / dEb)
        Rsum[h_] += rterm
        bad_R += np.sum(rterm - lp > 1e-9)
        maxviolR = max(maxviolR, (rterm - lp).max())
        U[h_] = Unew; V[h_] = Vnew
        seg_start[h_] = t
        dstart[h_] = dEa
        xa[h_] = Unew[:, 0]; xb[h_] = Vnew[:, 0]
    # final segment
    N = len(steps)
    dnow = np.maximum(tdist(U, V), eps)
    term = np.log(dnow / dstart)
    Ssum += term
    kk, pp, ii, length, ok, r = dy.pick_J(xa, xb, eps)
    bad_J += np.sum(~ok)
    mu = np.zeros(n)
    for key in dy.W:
        sel = (kk == key[0]) & (pp == key[1])
        if sel.any():
            mu[sel] = dy.mu(key[0], key[1], ii[sel], seg_start[sel], np.full(sel.sum(), N))
    bound = np.where(tdist1(xa, xb) == 0, 0.0, np.log1p(4 * mu / length))
    bad_S += np.sum(term - bound > 1e-9)
    maxviolS = max(maxviolS, (term - bound).max())
    total = np.log(dnow / dE0)
    assert np.allclose(total, Rsum + Ssum), "telescoping (2.1) failed"
    return dict(U0=U0, V0=V0, UN=U, VN=V, total=total, Rsum=Rsum, Ssum=Ssum, Rplus=Rplus,
                bad_R=bad_R, bad_S=bad_S, bad_J=bad_J, maxviolS=maxviolS, maxviolR=maxviolR)


def costs(steps):
    AR = 0.0; areaR = 0.0
    for st in steps:
        if st[0] == 'R':
            for (x0, y0, w, h, kind) in st[1]:
                AR += max(w, h) ** 2; areaR += w * h
    return AR, areaR


def run(name, steps, eps, n=20000, check_W=None):
    K = int(np.ceil(np.log2(1 / eps)))
    dy = Dyadic(steps, K)
    AR, areaR = costs(steps)
    AS = dy.AS
    MR = 1 + areaR
    BS = (2 + 4 * K) * AS
    print(f"=== {name}: N={len(steps)} steps, eps={eps:.4g}, K={K}, A_R={AR:.4f}, sum|R|={areaR:.4f}, A_S={AS:.4f}")
    lams = [0.5, 1, 2, 4, 8, 16, 32, 64, 128]
    FS, nuP, BS_, weak, P0, PN = FS_and_weak(steps, dy, n, rng, lams)
    if check_W is not None:
        h = check_W
        inAh = ((P0[:, 1] % h) < h / 2)
        inA1 = PN[:, 1] < 0.5
        print(f"  check W^-1(A_1)=A_h on {n} random points: mismatches = {np.sum(inAh != inA1)}")
    print(f"  nu(P) MC = {nuP:.4f}  vs M_R = 1+sum|R_i| = {MR:.4f}")
    for lam, lhs, rhs in weak:
        print(f"  weak-type: lambda={lam:7.2f}  nu(Y>lambda)={lhs:.5f}  <=  B_S/lambda={rhs:.5f}  {'OK' if lhs <= rhs + 3*np.sqrt(max(lhs,1e-9)/n) else 'VIOLATION?'}")
    intFS = FS.mean()
    boundFS = MR * (1 + np.log1p(4 * BS / MR)) if BS > 0 else MR * 0
    print(f"  int F_S du = {intFS:.4f}  <=  M_R(1+log(1+4B_S/M_R)) = {boundFS:.4f}")
    res = pair_test(steps, dy, n, eps, rng)
    print(f"  pointwise: R-step term > sum log^+ : {res['bad_R']} (max excess {res['maxviolR']:.2e});"
          f" shear-seg term > log(1+4mu/|J|): {res['bad_S']} (max excess {res['maxviolS']:.2e}); J-containment failures: {res['bad_J']}")
    # pointwise (2.3): need F_S at u and v -> recompute segments for the sampled pairs
    S_u, _, _ = point_segments(steps, res['U0'])
    S_v, _, _ = point_segments(steps, res['V0'])
    def FS_of(S, nn):
        ids = S[:, 0].astype(int)
        Y = dy.Y(S[:, 1], S[:, 2].astype(int), S[:, 3].astype(int) - 1)
        return np.bincount(ids, weights=np.log1p(4 * Y), minlength=nn)
    Fu = FS_of(S_u, n); Fv = FS_of(S_v, n)
    viol23 = res['Ssum'] - (Fu + Fv)
    print(f"  pointwise (2.3) Ssum <= F_S(u)+F_S(v): violations {np.sum(viol23 > 1e-9)} (max excess {viol23.max():.2e})")
    print(f"  MC: E[sum log^+ over R moves] = {res['Rplus'].mean():.4f}  <=  10 A_R = {10*AR:.4f}")
    lhs = res['total'].mean()
    rhs = 10 * AR + 2 * boundFS
    print(f"  MC: E[log(d_eps(u_N,v_N)/d_eps(u_0,v_0))] = {lhs:.4f} = E[Rsum] {res['Rsum'].mean():.4f} + E[Ssum] {res['Ssum'].mean():.4f}")
    print(f"      final bound 10A_R + 2M_R(1+log(1+4B_S/M_R)) = {rhs:.4f}")
    return res


if __name__ == '__main__':
    steps, h = build_W(8, 2)
    run("sweeping-parallel-bands W, B=8, J=2", steps, eps=2 * h, n=20000, check_W=h)
    for seed in range(4):
        rng2 = np.random.default_rng(100 + seed)
        st = build_random(60, rng2, pR=0.5, maxside=0.45, nstrip=4, maxshift=0.08)
        run(f"random composition #{seed}", st, eps=1 / 512, n=20000)
    # shear-heavy random composition with tiny strips near-dyadic positions
    rng3 = np.random.default_rng(7)
    st = build_random(200, rng3, pR=0.3, maxside=0.1, nstrip=6, maxshift=0.02)
    run("random small-scale composition", st, eps=1 / 1024, n=20000)
