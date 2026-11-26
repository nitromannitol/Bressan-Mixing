"""Referee check of Proposition 1.1 of ~/bressan-construct/research.md (17:05 version).

(1) beta = T4 o T3 o T2 o T1 exactly, on random dyadic-rational points (exact Fractions).
(2) The closed form (1.1) of F_s = beta^{-s} o S_{2^{-s}} o beta^s, exactly, for s = 1..8.
(3) The cost ingredients of the smooth quarter turn on (-1,1)^2 built from H = 1/2 ||xi||_{2p}^2:
    int_G chi(H) |D^2 H|_F <= 8  and  int_G |chi'(H)| |grad H|^2 <= 16, and the period 2|G| <= 8,
    so int |D v_0| <= T_q (8 + 16) <= 48 with T_q = |G|/2 <= 2; then cost <= 12 max(s1,s2)^2 per affine
    conjugate.  Checked by quadrature for p in {1, 2, 4, 8} with an explicit chi.
"""
from fractions import Fraction as Fr
import random
import numpy as np

random.seed(1)


def frac(v):
    return v - (v.numerator // v.denominator)


def beta(x, y):
    t = 2 * x
    return frac(t), (y + (t.numerator // t.denominator)) / 2


def beta_inv(u, v):
    # inverse of beta: second coordinate's leading bit gives the half
    w = 2 * v
    bit = w.numerator // w.denominator
    return (u + bit) / 2, frac(w)


def T1(x, y):
    return y, 1 - x


def T2(u, v):
    if Fr(1, 2) < v < 1 and 0 < u < 1:
        return 2 - 2 * v, (u + 1) / 2
    return u, v


def T3(u, v):
    if 0 < v < Fr(1, 2) and 0 < u < 1:
        return 1 - 2 * v, u / 2
    return u, v


def T4(x, y):
    return x, frac(y + Fr(1, 2))


def rev(k, s):
    r = 0
    for j in range(s):
        if k >> j & 1:
            r |= 1 << (s - 1 - j)
    return r


bad = 0
for _ in range(20000):
    x = Fr(random.randrange(1, 2**20), 2**20 + 1)   # avoid dyadic cut points
    y = Fr(random.randrange(1, 2**20), 2**20 + 3)
    if x == Fr(1, 2):
        continue
    if T4(*T3(*T2(*T1(x, y)))) != beta(x, y):
        bad += 1
print(f"(1) beta = T4 T3 T2 T1 exactly: {bad} mismatches out of 20000 points")

bad2 = 0
for s in range(1, 9):
    for _ in range(3000):
        x = Fr(random.randrange(1, 2**24), 2**24 + 1)
        y = Fr(random.randrange(1, 2**24), 2**24 + 7)
        u, v = x, y
        for _ in range(s):
            u, v = beta(u, v)
        v = frac(v + u / 2**s)            # S_{2^{-s}}
        for _ in range(s):
            u, v = beta_inv(u, v)
        t = 2**s * x
        k = t.numerator // t.denominator
        fx = frac(t)
        c = (y + fx).numerator // (y + fx).denominator
        m = (rev(k, s) + c) % 2**s
        pred = ((rev(m, s) + fx) / 2**s, frac(y + 2**s * x))
        if (u, v) != pred:
            bad2 += 1
print(f"(2) closed form (1.1) for s=1..8: {bad2} mismatches out of 24000 points")

# (3) quadrature of the turn ingredients
def chi_and_dchi(lam, a=0.02, b=0.48):
    # smooth step up on (0,a), 1 on [a,b], smooth step down on (b,1/2); int |chi'| = 2
    def sstep(t):
        t = np.clip(t, 0, 1)
        return t * t * t * (10 - 15 * t + 6 * t * t), 30 * t * t * (1 - t) ** 2
    up, dup = sstep(lam / a)
    dn, ddn = sstep((0.5 - lam) / (0.5 - b))
    chi = np.where(lam < a, up, np.where(lam > b, dn, 1.0))
    dchi = np.where(lam < a, dup / a, np.where(lam > b, -ddn / (0.5 - b), 0.0))
    chi = np.where((lam <= 0) | (lam >= 0.5), 0.0, chi)
    dchi = np.where((lam <= 0) | (lam >= 0.5), 0.0, dchi)
    return chi, dchi


n = 1601
g = np.linspace(-1, 1, n)
X, Y = np.meshgrid(g, g, indexing='ij')
dA = (g[1] - g[0]) ** 2
for p in [1, 2, 4, 8]:
    P = X ** (2 * p) + Y ** (2 * p)
    Nn = np.where(P > 0, P ** (1.0 / (2 * p)), 0.0)
    H = 0.5 * Nn ** 2
    with np.errstate(divide='ignore', invalid='ignore'):
        # gradient and Hessian of H = 1/2 N^2 analytically
        Hx = np.where(P > 0, Nn ** (2 - 2 * p) * X ** (2 * p - 1), 0.0)
        Hy = np.where(P > 0, Nn ** (2 - 2 * p) * Y ** (2 * p - 1), 0.0)
        # second derivatives
        Hxx = np.where(P > 0, (2 - 2 * p) * Nn ** (2 - 4 * p) * X ** (4 * p - 2) + (2 * p - 1) * Nn ** (2 - 2 * p) * X ** (2 * p - 2), 0.0)
        Hyy = np.where(P > 0, (2 - 2 * p) * Nn ** (2 - 4 * p) * Y ** (4 * p - 2) + (2 * p - 1) * Nn ** (2 - 2 * p) * Y ** (2 * p - 2), 0.0)
        Hxy = np.where(P > 0, (2 - 2 * p) * Nn ** (2 - 4 * p) * X ** (2 * p - 1) * Y ** (2 * p - 1), 0.0)
    chi, dchi = chi_and_dchi(H)
    D2 = np.sqrt(Hxx ** 2 + Hyy ** 2 + 2 * Hxy ** 2)
    I1 = np.nansum(chi * D2) * dA
    I2 = np.nansum(np.abs(dchi) * (Hx ** 2 + Hy ** 2)) * dA
    Garea = np.sum(H < 0.5) * dA
    maxgrad = np.sqrt(np.nanmax(np.where(H < 0.5, Hx ** 2 + Hy ** 2, 0)))
    print(f"(3) p={p}: int chi|D2H| = {I1:.3f} (<=8), int|chi'||gradH|^2 = {I2:.3f} (<=16), |G| = {Garea:.3f}, "
          f"T_q=|G|/2={Garea/2:.3f} (<=2), max|gradH| on G = {maxgrad:.3f} (<=1); bound T_q*(I1+I2) = {Garea/2*(I1+I2):.2f} (<=48)")
