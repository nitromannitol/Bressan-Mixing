"""Referee test of Lemma 2.2 of ~/bressan-carbon-rate/research.md (circular vortices, 14:27 version).

For a smooth circular vortex in B_R(c) whose reversed time-one map rotates the circle of radius r by -Theta(r):
  (pointwise)   log^+ d(Psi u, Psi v)/d(u,v) <= g(u) + g(v),
                g(z) = log(1 + 6 pi M_+nu(r)) + int_r^R |Theta'|,  r = d(z,c),
                M_+nu(r) = sup_delta nu([r,r+delta]) / mu([r,r+delta]),  dnu = rho^2|Theta'| drho, dmu = 2 pi rho drho;
  (integrated)  int log^+ dpi <= min(7R^2 + 19 c*, 45 c*(1 + log^+(1/c*)))  for pi with marginals <= Leb,
where c* = cost of the steady vortex Omega = Theta (run for unit time).
Pairs: u uniform on T^2, v = u + h e^{i phi}; both marginals are Lebesgue.
"""
import numpy as np
from math import pi, log

rng = np.random.default_rng(3)


def smoothstep(x):
    x = np.clip(x, 0, 1)
    return x * x * x * (10 - 15 * x + 6 * x * x)


def make_theta(params, R):
    """Theta(r) = sum_i A_i * (1 - smoothstep((r - r_i)/w_i)) (layers), vanishing near R."""
    def Theta(r):
        out = np.zeros_like(r, dtype=float)
        for (A, r0, w) in params:
            out += A * (1 - smoothstep((r - r0) / w))
        return np.where(r < R, out, 0.0)
    return Theta


def test(params, R, hs, npairs=200000, ngrid=20000):
    Theta = make_theta(params, R)
    rg = np.linspace(0, R, ngrid + 1)
    th = Theta(rg)
    dth = np.gradient(th, rg)
    # cost of steady vortex b = Theta(r) J(z-c): |Db|^2 = (Theta + r Theta')^2 + Theta^2
    c_star = np.trapz(2 * pi * rg * np.sqrt((th + rg * dth) ** 2 + th ** 2), rg)
    # cumulative nu and mu on grid
    nu_c = np.concatenate([[0], np.cumsum(0.5 * (rg[1:] ** 2 * np.abs(dth[1:]) + rg[:-1] ** 2 * np.abs(dth[:-1])) * np.diff(rg))])
    mu_c = pi * rg ** 2
    tail = nu_c[-1] - nu_c  # not used directly
    absd = np.abs(dth)
    intabs = np.concatenate([[0], np.cumsum(0.5 * (absd[1:] + absd[:-1]) * np.diff(rg))])
    tailabs = intabs[-1] - intabs  # int_r^R |Theta'|
    # M_+ nu at grid points (O(n^2) on a coarse subgrid)
    sub = np.arange(0, ngrid + 1, 20)
    Mp = np.zeros(len(sub))
    for a, i in enumerate(sub):
        j = np.arange(i + 1, ngrid + 1)
        if len(j) == 0:
            continue
        ratio = (nu_c[j] - nu_c[i]) / np.maximum(mu_c[j] - mu_c[i], 1e-300)
        Mp[a] = ratio.max()
    rsub = rg[sub]
    c = np.array([0.5, 0.5])

    def g(z):
        d = np.linalg.norm(z - c, axis=1)
        inside = d < R
        # M_+nu is not monotone; use the max over the two neighbouring subgrid points (conservative)
        k = np.clip(np.searchsorted(rsub, d) - 1, 0, len(rsub) - 2)
        Mv = np.maximum(Mp[k], Mp[k + 1])
        ta = np.interp(d, rg, tailabs)
        return np.where(inside, np.log1p(6 * pi * Mv) + ta, 0.0)

    def Psi(z):
        d = np.linalg.norm(z - c, axis=1)
        ang = -Theta(d)
        x, y = z[:, 0] - c[0], z[:, 1] - c[1]
        return np.column_stack([c[0] + np.cos(ang) * x - np.sin(ang) * y, c[1] + np.sin(ang) * x + np.cos(ang) * y])

    worst_pt = 0.0
    out = []
    for h in hs:
        U = rng.uniform(0, 1, (npairs, 2))
        phi = rng.uniform(0, 2 * pi, npairs)
        V = U + h * np.column_stack([np.cos(phi), np.sin(phi)])
        # disk at (0.5,0.5) with R<=0.25: no wrap-around needed for points near it; distances far from it are unchanged
        dpre = np.linalg.norm(U - V, axis=1)
        dpost = np.linalg.norm(Psi(U) - Psi(V), axis=1)
        lp = np.maximum(np.log(dpost / dpre), 0)
        bound_pt = g(U) + g(V)
        worst_pt = max(worst_pt, np.max(lp - bound_pt))
        out.append((h, lp.mean()))
    b1 = 7 * R ** 2 + 19 * c_star
    b2 = 45 * c_star * (1 + max(0.0, log(1 / c_star)))
    return c_star, worst_pt, out, b1, b2


cases = [
    ("one sharp layer, half turn", [(pi, 0.12, 0.002)], 0.2),
    ("one sharp layer, tiny amplitude", [(1e-3, 0.12, 0.001)], 0.2),
    ("two layers opposite", [(2.0, 0.05, 0.003), (-2.0, 0.15, 0.01)], 0.2),
    ("steep core", [(5.0, 0.002, 0.004), (0.5, 0.1, 0.05)], 0.2),
    ("small disk R=0.02", [(pi, 0.01, 0.0005)], 0.02),
]
for name, params, R in cases:
    c_star, wp, out, b1, b2 = test(params, R, hs=[1e-5, 1e-4, 1e-3, 1e-2, 5e-2])
    mx = max(v for _, v in out)
    print(f"{name:32s} R={R}: cost={c_star:.4g}; max(pointwise excess)={wp:.2e} (must be <= ~0); "
          f"max_h E log^+ = {mx:.4g} <= min(7R^2+19c, 45c(1+log+1/c)) = {min(b1, b2):.4g}  (ratio {mx/min(b1, b2):.4f})")
