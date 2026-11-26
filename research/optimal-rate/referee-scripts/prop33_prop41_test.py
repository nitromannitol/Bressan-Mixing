"""Referee tests for research.md Section 3.2 (Proposition 3.3) and Section 4.1 (Proposition 4.1).

Prop 3.3: for one block j (strips S_j^+ = [2^-j, 2^-j+1), S_j^- = [-2^-j+1, -2^-j)), compute in the scaled
variables of lines 523-526
  (a) T_paper  = 16 int_1^2 int_1^2 int_0^{2^{j-1}} g_{u1}(u2) * ( -C0odd(u2/32) ) du2 ds1 ds2   (the paper's Term_j)
  (b) the derivative at t=0 of the block functional
        Q_block(t) = 2 int_{S+} int_{S-} int_{-1/2}^{1/2} K_eps(h) [1/2 - 2 C0((h2 + P/4 - t)/P)] dh2 dy1 dx1,
      where S_j^+ moves up by t (b = (0, g(x1)), g = 1 on S^+, 0 on S^-), computed by a centered finite difference
      directly from K_eps(h) = (|h|+eps)^{-2}, without the paper's odd-part algebra.
  If the paper's sign is right, (b) = +(a); the referee's derivation gives (b) = -(a).
Prop 4.1: check (T_B^{-1} S T_B)(x,y) = (x, y + {2^B x}/10) for y < 9/10, and the total variation of {2^B x}/10.
"""
import numpy as np


def C0(u):
    v = (u + 0.5) % 1.0 - 0.5
    return 0.25 - np.abs(v)


def C0odd(v):
    return 0.5 * (C0(v + 0.25) - C0(-v + 0.25))


def gauss(n, a, b):
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w


def paper_term(j, alpha, nu=20000):
    s, ws = gauss(12, 1.0, 2.0)
    # u2 grid: composite Gauss on each half period of length 16 (kinks of C0odd at multiples of 8)
    U = 2.0 ** (j - 1)
    edges = np.arange(0.0, U + 1e-9, 8.0)
    xs, wx = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        x, w = gauss(40, a, b); xs.append(x); wx.append(w)
    u2 = np.concatenate(xs); w2 = np.concatenate(wx)
    tot = 0.0
    for s1, w1 in zip(s, ws):
        for s2, ww2 in zip(s, ws):
            u1 = s1 + s2
            r = np.sqrt(u1 ** 2 + u2 ** 2)
            g = u2 / ((r + alpha) ** 3 * r)
            tot += w1 * ww2 * np.sum(w2 * g * (-C0odd(u2 / 32.0)))
    return 16 * tot


def block_derivative(j, alpha, dt=1e-4):
    """d/dt Q_block at t=0 in scaled variables (powers of 2^j cancel exactly as in the paper)."""
    s, ws = gauss(12, 1.0, 2.0)
    U = 2.0 ** (j - 1)
    edges = np.arange(-U, U + 1e-9, 4.0)
    xs, wx = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        x, w = gauss(40, a, b); xs.append(x); wx.append(w)
    u2 = np.concatenate(xs); w2 = np.concatenate(wx)
    def Q(t):  # t in scaled units (t_real = 2^-j t); P = 32 in scaled units
        tot = 0.0
        for s1, w1 in zip(s, ws):
            for s2, ww2 in zip(s, ws):
                u1 = s1 + s2
                r = np.sqrt(u1 ** 2 + u2 ** 2)
                K = 1.0 / (r + alpha) ** 2
                tot += w1 * ww2 * np.sum(w2 * K * (0.5 - 2 * C0((u2 + 8.0 - t) / 32.0)))
        return 2 * tot
    return (Q(dt) - Q(-dt)) / (2 * dt)


if __name__ == '__main__':
    print("Prop 3.3, one block j (scaled):")
    for j in (7, 8, 10, 12):
        for alpha in (0.0, 1 / 64, 1 / 16):
            a = paper_term(j, alpha)
            b = block_derivative(j, alpha)
            print(f"  j={j:2d} alpha={alpha:.4f}:  paper Term_j = {a:+.6f}   direct dQ_block/dt = {b:+.6f}")
    print("  (paper claims Term_j >= 0.0022 and dQ/dt = +sum Term_j)")

    print("\nProp 4.1, baker conjugation:")
    rng = np.random.default_rng(0)
    for B in (1, 3, 6):
        x = rng.random(100000); y = rng.random(100000) * 0.9
        N = 2 ** B
        xp = (N * x) % 1.0; yp = (y + np.floor(N * x)) / N          # T_B
        ypp = yp + xp / (10 * N)                                      # S
        x2 = (xp + np.floor(N * ypp)) / N; y2 = (N * ypp) % 1.0     # T_B^{-1}
        err = max(np.abs(x2 - x).max(), np.abs(y2 - (y + ((N * x) % 1.0) / 10)).max())
        xx = (np.arange(200000) + 0.5) / 200000
        prof = ((N * xx) % 1.0) / 10
        tv = np.abs(np.diff(np.concatenate([prof, prof[:1]]))).sum()
        print(f"  B={B}: max |conjugate - (x, y+{{2^B x}}/10)| = {err:.2e};  TV of profile = {tv:.4f}  (2^B/10 = {N/10:.4f}, 2^B/5 = {N/5:.4f})")
