"""Referee tests for research.md Section 2 (Lemmas 2.1-2.4, constants of Theorem 2.5)
and Section 3.1 (Theorem 3.1 crossing-pair constant).  Small grids only (runs in < 1 min).

  A. Lemma 2.1(3): weak-(1,1) ratio  sup_lam lam*|{|Tg|>lam}| / ||g||_1  (claimed <= 63), FFT on a big box.
  B. Lemma 2.1(2): ||T eta||_inf / ||d_zbar eta||_inf  (claimed <= 6) for bumps in B_1.
  C. Lemma 2.2(1): explicit construction Phi = K*((d_z chi)(f+E1) - (d_zbar chi)E2), phi = Re Phi,
     check ||phi||_{L^inf(B1)} <= m+eps and int_{B_{1/2}}|f-phi| <= 145 eps (1+log^+(m/eps)).
  D. Lemma 2.2(2): conjugation P with |det P|=1, ||P||,||P^-1|| <= 2/sqrt(gamma).
  E. Lemma 2.3: |U - iota a_q (x) n_q| <= 6 gamma + 2 pi/Q.
  F. Lemma 2.4: ||b||_2 <= sqrt2 ||Db||_1 for mean-zero fields.
  G. Concavity of u(1+log^+(1/u)) (used in Step 7.4, rank-2 Scheffe error) -- it is NOT concave;
     u(1+log(1+1/u)) is concave and dominates it.
  H. Constants (2.3), Step 7 arithmetic, Step 8 recursion W_{k+1} <= A0 2^{5W_k}, in log domain.
  I. Theorem 3.1: 2 int_Omega log(1+D/l(z)) dz <= 6 D^2 and |{l<t}| <= pi D t for random convex polygons.
"""
import numpy as np
from math import log, log2, sqrt, pi, exp, ceil

rng = np.random.default_rng(7)

# ---------------------------------------------------------------- A, B
def T_fft(g, h):
    n = g.shape[0]
    k = np.fft.fftfreq(n, d=h)
    K1, K2 = np.meshgrid(k, k, indexing='ij')
    den = K1 - 1j * K2
    m = np.where(den == 0, 0, (K1 + 1j * K2) / np.where(den == 0, 1, den))
    return np.fft.ifft2(m * np.fft.fft2(g))

n, Lbox = 1024, 16.0
h = Lbox / n
x = (np.arange(n) - n // 2) * h
X1, X2 = np.meshgrid(x, x, indexing='ij')
Z = X1 + 1j * X2
worst = 0
for trial in range(6):
    g = np.zeros((n, n), complex)
    for _ in range(rng.integers(1, 6)):
        c = rng.uniform(-2, 2) + 1j * rng.uniform(-2, 2)
        r = rng.uniform(0.03, 0.3)
        g += np.exp(1j * rng.uniform(0, 2 * pi)) * (np.abs(Z - c) < r)
    Tg = np.abs(T_fft(g, h))
    L1 = np.abs(g).sum() * h * h
    vals = np.sort(Tg.ravel())[::-1]
    lam = vals[:: max(1, len(vals) // 4000)]
    cnt = np.searchsorted(-vals, -lam, side='left')  # #{|Tg| > lam}
    ratio = np.max(lam * cnt * h * h) / L1
    worst = max(worst, ratio)
print(f"A. Lemma 2.1(3): max weak-(1,1) ratio over 6 tests = {worst:.3f}  (claimed bound 63)")

# B: eta(z) = (1-|z|^2)_+^3, d_zbar eta = 0.5*(d1 + i d2) eta
eta = np.clip(1 - np.abs(Z) ** 2, 0, None) ** 3
d1, d2 = np.gradient(eta, h, h)
dzb = 0.5 * (d1 + 1j * d2)
# T eta = K * d_zbar eta  =  multiplier applied to eta
Teta = T_fft(eta.astype(complex), h)
print(f"B. Lemma 2.1(2): ||T eta||_inf / ||d_zbar eta||_inf = {np.abs(Teta).max() / np.abs(dzb).max():.3f}  (claimed <= 6)")

# ---------------------------------------------------------------- C  Lemma 2.2(1)
hc = 0.025
xs = np.arange(-2 + hc / 2, 2, hc)
Y1, Y2 = np.meshgrid(xs, xs, indexing='ij')
ZZ = Y1 + 1j * Y2
R = np.abs(ZZ)
inB2 = R < 2
def chi_rad(r):  # smooth radial cutoff, 1 on r<=1.5, 0 on r>=2 (|chi'| <= 3 approx)
    t = np.clip((r - 1.5) / 0.5, 0, 1)
    return 1 - (t ** 3 * (10 - 15 * t + 6 * t * t))
chi = chi_rad(R)
c1, c2 = np.gradient(chi, hc, hc)
dz_chi, dzb_chi = 0.5 * (c1 - 1j * c2), 0.5 * (c1 + 1j * c2)
src_mask = (R > 1.45) & (R < 2)
src_pts = ZZ[src_mask]
tgt_mask = R < 1
tgt_pts = ZZ[tgt_mask]

def lemma22_test(w, name):
    a1, a2 = np.gradient(w, hc, hc)
    dzb_w, dz_w = 0.5 * (a1 + 1j * a2), 0.5 * (a1 - 1j * a2)
    f = np.clip(dzb_w.real, 0, None)
    E1, E2 = dzb_w - f, dz_w
    m = f[inB2].sum() * hc * hc
    eps = (np.abs(E1)[inB2].sum() + np.abs(E2)[inB2].sum()) * hc * hc
    s = (dz_chi * dzb_w - dzb_chi * dz_w)[src_mask]  # (d_z chi)(f+E1) - (d_zbar chi) E2
    Phi = np.zeros(len(tgt_pts), complex)
    for i0 in range(0, len(tgt_pts), 2000):
        zt = tgt_pts[i0:i0 + 2000, None]
        Phi[i0:i0 + 2000] = (s[None, :] / (pi * np.conj(zt - src_pts[None, :]))).sum(1) * hc * hc
    phi = Phi.real
    ft = f[tgt_mask]
    half = np.abs(tgt_pts) < 0.5
    lhs = np.abs(ft - phi)[half].sum() * hc * hc
    rhs = 145 * eps * (1 + max(0.0, log(m / eps)))
    print(f"   {name:34s} m={m:9.3f} eps={eps:8.4f} ||phi||_inf={np.abs(phi).max():8.3f} <= m+eps={m+eps:8.3f}: "
          f"{np.abs(phi).max() <= m + eps};  L1(B_1/2)={lhs:.4f}, ratio to 145eps(1+log+)={lhs/rhs:.5f}")

print("C. Lemma 2.2(1):")
zb = np.conj(ZZ)
for H, r, c in [(50, 0.05, 0.0), (200, 0.03, 0.2 + 0.1j), (20, 0.2, -0.3j)]:
    a = 1 + H * np.exp(-np.abs(ZZ - c) ** 2 / r ** 2)
    lemma22_test(zb * a, f"w = zbar*(1+{H} spike r={r})")
# a field with Re d_zbar w strongly concentrated but d_z w not small
lemma22_test(np.conj(ZZ) + 0.3 * ZZ ** 2 + 0.05 * np.exp(-np.abs(ZZ) ** 2 / 0.01) * zb, "w = zbar + 0.3 z^2 + bump*zbar")
w = zb.copy()
for _ in range(8):
    c = rng.uniform(-1.2, 1.2) + 1j * rng.uniform(-1.2, 1.2)
    w = w + rng.uniform(0.01, 0.1) * np.exp(1j * rng.uniform(0, 2 * pi)) * np.exp(-np.abs(ZZ - c) ** 2 / rng.uniform(0.002, 0.05)) * (ZZ - c)
lemma22_test(w, "w = zbar + 8 random vortex bumps")

# ---------------------------------------------------------------- D  Lemma 2.2(2)
def conj_P(M0):
    a, b, c = M0[0, 0], M0[0, 1], M0[1, 0]
    det = -(a * a + b * c)
    lam = sqrt(abs(det))
    if det < 0:
        ev, V = np.linalg.eig(M0)
        v1 = np.real(V[:, np.argmax(ev.real)]); v1 /= np.linalg.norm(v1)
        Rm = np.array([[v1[0], -v1[1]], [v1[1], v1[0]]])
        s = (Rm.T @ M0 @ Rm)[0, 1]
        P = Rm @ np.array([[1, -s / (2 * lam)], [0, 1]])
        N0 = np.diag([1.0, -1.0])
    else:
        th = np.linspace(0, 2 * pi, 4001)
        dets = c * np.cos(th) ** 2 - b * np.sin(th) ** 2 - 2 * a * np.cos(th) * np.sin(th)
        k = np.argmax(np.abs(dets)); v1 = np.array([np.cos(th[k]), np.sin(th[k])])
        sg = np.sign(dets[k]); v2 = sg / lam * (M0 @ v1)
        D = np.linalg.det(np.column_stack([v1, v2]))
        P = np.column_stack([v1, v2]) / sqrt(D) @ np.diag([1, sg])
        N0 = np.array([[0.0, -1.0], [1.0, 0.0]])
    return P, lam, N0

worstD = 0; worst_ratio = 0
for _ in range(20000):
    a, b, c = rng.normal(size=3)
    M0 = np.array([[a, b], [c, -a]]); M0 /= np.linalg.norm(M0)
    P, lam, N0 = conj_P(M0)
    err = np.abs(np.linalg.inv(P) @ M0 @ P - lam * N0).max()
    worstD = max(worstD, err, abs(abs(np.linalg.det(P)) - 1))
    gam = lam ** 2
    worst_ratio = max(worst_ratio, max(np.linalg.norm(P, 2), np.linalg.norm(np.linalg.inv(P), 2)) * sqrt(gam) / 2)
print(f"D. Lemma 2.2(2): max conjugation / det error {worstD:.2e};  max ||P||_op*sqrt(gamma)/2 = {worst_ratio:.4f} (claimed <= 1)")

# ---------------------------------------------------------------- E  Lemma 2.3
worstE = 0
for _ in range(20000):
    gam = 10 ** rng.uniform(-6, log(0.25, 10))
    Q = int(rng.integers(4, 200))
    # near-degenerate traceless: rank-one a(x)n plus small perturbation
    th = rng.uniform(0, pi)
    U = np.outer([np.cos(th), np.sin(th)], [-np.sin(th), np.cos(th)]) * rng.choice([-1, 1])
    U = U + rng.normal(size=(2, 2)) * gam * rng.uniform(0, 1)
    U -= np.trace(U) / 2 * np.eye(2); U /= np.linalg.norm(U)
    if abs(np.linalg.det(U)) >= gam:
        continue
    best = min(np.linalg.norm(U - io * np.outer([np.cos(pi * q / Q), np.sin(pi * q / Q)], [-np.sin(pi * q / Q), np.cos(pi * q / Q)]))
               for q in range(1, Q + 1) for io in (-1, 1))
    worstE = max(worstE, best / (6 * gam + 2 * pi / Q))
print(f"E. Lemma 2.3: max ratio |U - iota a_q n_q| / (6 gamma + 2pi/Q) = {worstE:.4f} (claimed <= 1)")

# ---------------------------------------------------------------- F  Lemma 2.4
nF = 128; hF = 1.0 / nF
xf = np.arange(nF) * hF
F1, F2 = np.meshgrid(xf, xf, indexing='ij')
worstF = 0
for trial in range(30):
    b = []
    for comp in range(2):
        f = np.zeros((nF, nF))
        if trial % 2 == 0:  # random trig polynomial
            for _ in range(6):
                k1, k2 = rng.integers(-6, 7, size=2)
                f += rng.normal() * np.cos(2 * pi * (k1 * F1 + k2 * F2) + rng.uniform(0, 2 * pi))
        else:  # concentrated bumps (Db concentrated)
            for _ in range(3):
                c = rng.uniform(0, 1, 2); r = rng.uniform(0.01, 0.1)
                d1 = (F1 - c[0] + 0.5) % 1 - 0.5; d2 = (F2 - c[1] + 0.5) % 1 - 0.5
                f += rng.normal() * np.exp(-(d1 ** 2 + d2 ** 2) / r ** 2)
        b.append(f - f.mean())
    L2 = sqrt(sum((bb ** 2).mean() for bb in b))
    grads = [np.gradient(bb, hF, hF) for bb in b]
    Db = np.sqrt(sum(g0 ** 2 + g1 ** 2 for g0, g1 in grads)).mean()
    worstF = max(worstF, L2 / (sqrt(2) * Db))
print(f"F. Lemma 2.4: max ||b||_2 / (sqrt2 ||Db||_1) = {worstF:.4f} (claimed <= 1)")

# ---------------------------------------------------------------- G  concavity
psi0 = lambda u: u * (1 + max(0.0, log(1 / u)))
psi1 = lambda u: u * (1 + log(1 + 1 / u))
hh = 1e-3
sd0 = psi0(1 + hh) - 2 * psi0(1) + psi0(1 - hh)
us = np.linspace(1e-4, 50, 20001)
p1 = us * (1 + np.log(1 + 1 / us))
sd1 = np.max(p1[2:] - 2 * p1[1:-1] + p1[:-2])
dom = min(psi1(u) - psi0(u) for u in us)
print(f"G. second difference of u(1+log^+(1/u)) at u=1: {sd0:.2e} (>0: not concave);  "
      f"max second difference of u(1+log(1+1/u)) on grid: {sd1:.2e} (<=0: concave);  min(psi1-psi0) = {dom:.2e}")

# ---------------------------------------------------------------- H  constants of Theorem 2.5
print("H. Theorem 2.5 constants:")
for M1 in [2.0, 10.0, 1e3, 1e6, 1e12]:
    K = ceil(1e4 * M1); Q = ceil(1e6 * K * M1); gam = 1 / (1e6 * K * M1)
    C = 1e6 * (Q + 1) * K * M1
    R0 = 2 * sqrt(log(C))
    ok23 = (R0 >= 10) and ((R0 + 2) ** 2 / 3 <= 0.48 * R0 ** 2) and (2 * log(C) <= log(1e42) + 8 * log(M1))
    log10J = 280 + 48 * log(M1, 10)
    # rank-2 Scheffe error: 1e8 gam^{-3/2} e^{(R0+2)^2/3} M1 * 10 / J^{1/4}  (log10)
    lerr = 8 - 1.5 * log(gam, 10) + (R0 + 2) ** 2 / 3 / log(10) + log(M1, 10) + 1 - log10J / 4
    # rank-1: 8[3M1/K + 12K(6gam+2pi/Q)M1 + 12K sqrt2 M1/sqrt J]
    r1 = 8 * (3 * M1 / K + 12 * K * (6 * gam + 2 * pi / Q) * M1) + 8 * 12 * K * sqrt(2) * M1 * 10 ** (-log10J / 2)
    print(f"   M1={M1:8.0e}: R0={R0:6.2f}, (2.3) ok={ok23}, log10(rank-2 err)={lerr:7.2f} (need < -3), rank-1 total={r1:.5f} (<0.006)")

# Step 8 recursion: W_{k+1} <= A0 * 2^{5 W_k}, checked in log2 domain with y_k = tau_k = sigma_k = 2^{-W}
def log2_W_next(W, M1):
    K = ceil(1e4 * M1); Q = ceil(1e6 * K * M1); gam = 1 / (1e6 * K * M1)
    C = 1e6 * (Q + 1) * K * M1; R0 = 2 * sqrt(log(C))
    l2y = -W  # log2 y
    # D = (Q+1)(3/tau + 8M1/sigma + 100) + 1e6 M1 (R0+2)^2 / (gam^{5/2} sigma^2), with tau=sigma=y
    l2D = max(log2(Q + 1) + log2(3 + 8 * M1 + 100 * 2 ** l2y) - l2y if W < 900 else log2(Q + 1) + log2(3 + 8 * M1) - l2y,
              log2(1e6 * M1 * (R0 + 2) ** 2) - 2.5 * log2(gam) - 2 * l2y) + 1  # +1: max(a,b) <= a+b <= 2max
    l2B = l2D + log2(1e4) + 0.01
    l2N = 2 * l2B
    l2BC = l2B + log2(C)
    # 1/s = (1/sigma)(BC)^N  ->  log2(1/s) = W + 2^{l2N} * l2BC
    # W_{k+1} = log2(1/tau_{k+1}) = log2(1e6 (Q+1) K M1^2) + 2 log2(1/s)
    # return log2(W_{k+1}) computed stably
    l2_term = l2N + log2(l2BC)  # log2(2^{l2N} * l2BC)
    l2_inv_s = l2_term + log2(1 + W * 2 ** (-l2_term))
    W_next_log2 = log2(2) + l2_inv_s + log2(1 + log2(1e6 * (Q + 1) * K * M1 ** 2) * 2 ** (-l2_inv_s - 1))
    A0l2 = log2(1e100) + 15 * log2(M1)
    return W_next_log2, A0l2 + 5 * W

worst8 = -1e9
for M1 in [2.0, 10.0, 1e3, 1e6]:
    for W in [10, 11, 14, 20, 50, 200, 1000, 1e5]:
        a, b = log2_W_next(W, M1)
        worst8 = max(worst8, a - b)
print(f"   Step 8: max over tests of log2(W_(k+1)) - log2(A0 2^(5W_k)) = {worst8:.2f} (need <= 0)")

# ---------------------------------------------------------------- I  Theorem 3.1
worstI = 0; worstI2 = 0
for trial in range(40):
    kpts = int(rng.integers(3, 12))
    ang = np.sort(rng.uniform(0, 2 * pi, kpts))
    rad = rng.uniform(0.3, 1.0, kpts) if trial % 3 else np.ones(kpts)
    P = np.column_stack([rad * np.cos(ang) * rng.uniform(0.05, 1), rad * np.sin(ang)])
    from scipy.spatial import ConvexHull
    hull = ConvexHull(P); V = P[hull.vertices]
    Dm = max(np.linalg.norm(p - q) for p in V for q in V)
    lo, hi = V.min(0), V.max(0)
    S = rng.uniform(lo, hi, size=(200000, 2))
    # signed distance to edges (positive inside, CCW order from ConvexHull)
    ell = np.full(len(S), np.inf)
    for i in range(len(V)):
        p, q = V[i], V[(i + 1) % len(V)]
        e = q - p; nrm = np.array([-e[1], e[0]]) / np.linalg.norm(e)  # inward normal for CCW
        ell = np.minimum(ell, (S - p) @ nrm)
    inside = ell > 0
    box = np.prod(hi - lo)
    integral = 2 * np.mean(np.where(inside, np.log(1 + Dm / np.where(inside, ell, 1)), 0)) * box
    worstI = max(worstI, integral / (6 * Dm * Dm))
    for t in np.linspace(0.01, 1, 20) * ell[inside].max():
        worstI2 = max(worstI2, np.mean(inside & (ell < t)) * box / (pi * Dm * t))
print(f"I. Theorem 3.1: max 2*int log(1+D/l) / (6D^2) = {worstI:.4f} (<=1);  max |{{l<t}}|/(pi D t) = {worstI2:.4f} (<=1)")
