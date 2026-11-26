"""Second referee, script 2: numerical checks of Lemma 2.1(2),(3) and Lemma 2.2(1).
T g := K * dbar g, K = 1/(pi zbar), multiplier (xi1+i xi2)/(xi1-i xi2).
Computed by FFT on a large periodic box (periodization error is O(area/box^2)).
Run: python3 t2_lemmas_21_22part1.py
"""
import numpy as np

Lbox, n = 16.0, 1024          # box [-8,8)^2, h = 1/64
h = Lbox / n
x = (np.arange(n) - n // 2) * h
X, Y = np.meshgrid(x, x, indexing="ij")
Z = X + 1j * Y
k = np.fft.fftfreq(n, h)
K1, K2 = np.meshgrid(k, k, indexing="ij")
den = K1 - 1j * K2
mult = np.where(np.abs(den) > 0, (K1 + 1j * K2) / np.where(np.abs(den) > 0, den, 1), 0)

def T(g):
    return np.fft.ifft2(mult * np.fft.fft2(g))

def dz(g):    # d/dz = (d1 - i d2)/2
    G = np.fft.fft2(g); return np.fft.ifft2(np.pi * 1j * (K1 - 1j * K2) * G)

def dzb(g):   # d/dzbar = (d1 + i d2)/2
    G = np.fft.fft2(g); return np.fft.ifft2(np.pi * 1j * (K1 + 1j * K2) * G)

def bump(r, r0, r1):  # smooth radial: 1 on r<r0, 0 on r>r1
    t = np.clip((r - r0) / (r1 - r0), 0, 1)
    f = lambda s: np.where(s > 0, np.exp(-1 / np.maximum(s, 1e-300)), 0)
    return f(1 - t) / (f(1 - t) + f(t))

R = np.abs(Z)
# ---- Lemma 2.1(2): ||T eta||_inf <= 6 ||dbar eta||_inf, supp eta in B_1 ----
worst = 0
for (r0, r1) in [(0.5, 0.99), (0.0, 0.99), (0.8, 0.99), (0.2, 0.6)]:
    eta = bump(R, r0, r1)
    for shift in [0, 0.3]:
        e2 = eta * (1 + shift * X)  # non-radial variant, still supported in B_1
        ratio = np.abs(T(e2)).max() / np.abs(dzb(e2)).max()
        worst = max(worst, ratio)
print(f"L2.1(2): max ||T eta||_inf/||dbar eta||_inf = {worst:.3f}  (claim <= 6)")
# symmetry check int eta T g = int T eta g
rng = np.random.default_rng(0)
g = bump(np.abs(Z - 0.7), 0, 0.5) * (1 + 1j * X)
eta = bump(np.abs(Z + 0.4j), 0.2, 0.9)
print(f"L2.1(2): symmetry |int eta Tg - int (T eta) g| = {abs(np.sum(eta*T(g)) - np.sum(T(eta)*g))*h*h:.2e}")
# outside-support formula vs FFT at a few points
zs = [3.0 + 0j, -2 + 2j, 0.5 - 2.5j]
for z0 in zs:
    dd = np.conj(z0) - np.conj(Z); msk = np.abs(dd) > 1e-9
    direct = -np.sum(g[msk] / dd[msk]**2) * h * h / np.pi
    i0 = np.argmin(np.abs(Z - z0))
    print(f"L2.1(1): outside-support formula at {z0}: direct {direct:.5f}, FFT {T(g).flat[i0]:.5f}")

# ---- Lemma 2.1(3): weak (1,1), lambda*|{|Tg|>lambda}|/||g||_1 <= 63 ----
worst = 0
tests = {
    "small disk": bump(R, 0.0, 0.1),
    "square": ((np.abs(X) < 0.3) & (np.abs(Y) < 0.3)).astype(float),
    "spikes": sum(bump(np.abs(Z - c), 0, 0.03) * s for c, s in
                  [(0.5, 1), (-1 + 1j, -2), (1.5j, 3), (-0.7 - 0.7j, 1j)]),
    "dipole": bump(np.abs(Z - 0.05), 0, 0.04) - bump(np.abs(Z + 0.05), 0, 0.04),
}
for name, g in tests.items():
    Tg = np.abs(T(g)); l1 = np.sum(np.abs(g)) * h * h
    lams = np.quantile(Tg, np.linspace(0.5, 0.99999, 400))
    r = max(lam * np.sum(Tg > lam) * h * h / l1 for lam in lams)
    worst = max(worst, r)
    print(f"L2.1(3): {name:10s} sup lambda|{{|Tg|>lambda}}|/||g||_1 = {r:.3f}")
print(f"L2.1(3): worst {worst:.3f} (claim <= 63)")

# ---- Lemma 2.2(1): Scheffe ----
chi = bump(R, 1.5, 1.99)
etac = bump(R, 0.5, 0.99)
dzchi, dzbchi = dz(chi), dzb(chi)
Kker = np.where(R > 0, 1 / (np.pi * np.conj(np.where(R > 0, Z, 1))), 0)
B2, B1, Bh = R < 2, R < 1, R < 0.5
sub = (slice(None, None, 4), slice(None, None, 4))
def Phi_direct(src):
    """Phi(z) = int K(z-zeta) src(zeta) dzeta at subgrid points of B_1 (src lives on the annulus)."""
    zs = Z[sub][B1[sub]]
    zeta = Z[np.abs(src) > 0]; sv = src[np.abs(src) > 0]
    out = np.empty(zs.shape, complex)
    for i0 in range(0, len(zs), 200):
        d = zs[i0:i0+200, None] - zeta[None, :]
        out[i0:i0+200] = (sv[None, :] / (np.pi * np.conj(d))).sum(1) * h * h
    return out
cases = {
    "vortex spike a=.1": np.conj(Z) / (R**2 + 0.01) * 0.02,
    "rank1 strip": (np.tanh((X - 0.2) / 0.04) * 0.1) + 0j,
    "affine+bump": np.conj(Z) * 0.3 + 0.05 * bump(np.abs(Z - 0.3), 0, 0.3) * (1 + 1j),
    "antiholo+osc": np.conj(Z)**2 * 0.2 + 0.01 * np.sin(20 * X) * np.cos(17 * Y),
}
for name, w in cases.items():
    w = w * bump(R, 2.5, 3.5)  # smooth, compactly supported, unchanged on B_2
    A = dzb(w); E2 = dz(w)
    f = np.maximum(np.real(A), 0.0)      # f >= 0 real
    E1 = A - f
    m = np.sum(f[B2]) * h * h
    eps = (np.sum(np.abs(E1[B2])) + np.sum(np.abs(E2[B2]))) * h * h
    src = (dzchi * (f + E1) - dzbchi * E2) * B2 * (R > 1.4)
    Phi = Phi_direct(src)
    phi = np.real(Phi)
    linf = np.abs(phi).max()
    zs = Z[sub][B1[sub]]; inh = np.abs(zs) < 0.5
    l1err = np.sum(np.abs(f[sub][B1[sub]] - phi)[inh]) * (4 * h)**2
    bound = 145 * eps * (1 + max(0, np.log(m / eps)))
    # also check the identity chi(f+E1) = T(chi E2) + Phi on B_1
    ident = np.abs((f + E1 - T(chi * E2))[sub][B1[sub]] - Phi).max()
    print(f"L2.2(1) {name:18s}: m={m:.3f} eps={eps:.3f} ||phi||_inf={linf:.3f}<=m+eps={m+eps:.3f}; "
          f"L1err={l1err:.4f}, ratio to bound={l1err/bound:.4f}; identity err={ident:.1e}")
