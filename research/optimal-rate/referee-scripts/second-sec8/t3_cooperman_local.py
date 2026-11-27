"""Second referee, Section 8, Proposition 8.3 Step 3 Piece I (shear part).
Checks Cooperman's normal-leg estimate (research.md Thm 3.5, lines 681-689) on non-convex domains D:
   int_D |(v(z)-v(p(z)))·(p(z)-z)| / r(z)^2 dz  <=  11 int_D |Dv|,
for a 1D shear v(z) = g(z·n) e (e = n^perp), where r(z) = dist(z, D^c) and p(z) is a closest point of D^c.
Domains: disk images under a swirl and a cat-like linear map (thin filaments), unions of ellipses with
thin necks, a random 'blob'. Profiles g' concentrated on thin layers (the singular-shear case)."""
import numpy as np
from scipy import ndimage
N = 1024; h = 1.0/N
x = (np.arange(N)+0.5)*h
X, Y = np.meshgrid(x, x, indexing='ij')
rng = np.random.RandomState(1)
def domains():
    c = (0.5, 0.5)
    # swirl image of a disk: inverse map rotates by angle depending on radius
    R = np.sqrt((X-c[0])**2+(Y-c[1])**2); TH = np.arctan2(Y-c[1], X-c[0])
    for k in [3.0, 12.0]:
        th0 = TH - k*R
        x0 = c[0] + R*np.cos(th0); y0 = c[1] + R*np.sin(th0)
        yield "swirled disk k=%g" % k, ((x0-0.62)**2 + (y0-0.5)**2 < 0.12**2)
    # image of disk under linear map [[2,1],[1,1]]^k (area-preserving), restricted to the unit box
    for kk in [1, 2]:
        A = np.linalg.matrix_power(np.array([[2.,1.],[1.,1.]]), kk); Ai = np.linalg.inv(A)
        u = Ai[0,0]*(X-0.5)+Ai[0,1]*(Y-0.5); v = Ai[1,0]*(X-0.5)+Ai[1,1]*(Y-0.5)
        yield "cat^%d disk" % kk, (u**2+v**2 < 0.08**2)
    D = np.zeros_like(X, bool)
    for j in range(6):
        a, b = rng.uniform(0.03, 0.2), rng.uniform(0.005, 0.05); t = rng.uniform(0, np.pi)
        cx, cy = rng.uniform(0.25, 0.75, 2)
        u = np.cos(t)*(X-cx)+np.sin(t)*(Y-cy); v = -np.sin(t)*(X-cx)+np.cos(t)*(Y-cy)
        D |= (u/a)**2+(v/b)**2 < 1
    yield "union of thin ellipses", D
    f = np.zeros_like(X)
    for j in range(40):
        cx, cy = rng.uniform(0.2, 0.8, 2); s = rng.uniform(0.01, 0.06)
        f += np.exp(-((X-cx)**2+(Y-cy)**2)/s**2)
    yield "random blob", f > 0.6
def profile(kind, s, levels):
    # returns g'(s) on the array s (values of z·n); layers are placed at levels z·n of points of D
    if kind == "layers":
        out = np.zeros_like(s)
        for lv in levels[:8]:
            out += rng.choice([-1, 1])*np.exp(-((s-lv)/(3*h))**2)
        return out
    if kind == "single":
        return np.exp(-((s-levels[0])/(2*h))**2)
    return np.sin(37*s) + 0.3*np.cos(5*s)
worst = 0
for name, D in domains():
    dist, inds = ndimage.distance_transform_edt(D, return_indices=True)
    r = dist*h
    PX = X[inds[0], inds[1]]; PY = Y[inds[0], inds[1]]
    for kind in ["layers", "single", "smooth"]:
        for t in rng.uniform(0, np.pi, 3):
            n = np.array([np.cos(t), np.sin(t)]); e = np.array([-n[1], n[0]])
            sz = X*n[0]+Y*n[1]
            # g = antiderivative of g' on a fine 1D grid in s
            pts = np.flatnonzero(D.ravel()); pick = rng.choice(pts, 8)
            levels = sz.ravel()[pick]
            ss = np.linspace(-0.5, 1.6, 200001); gp = profile(kind, ss, levels)
            g = np.concatenate([[0], np.cumsum(0.5*(gp[1:]+gp[:-1])*np.diff(ss))])
            gz = np.interp(sz, ss, g); sp = PX*n[0]+PY*n[1]; gpz = np.interp(sp, ss, g)
            # (v(z)-v(p))·(p-z) = (g(z·n)-g(p·n)) e·(p-z)
            num = np.abs((gz-gpz)*((PX-X)*e[0]+(PY-Y)*e[1]))
            m = D & (r > 0)
            lhs = (num[m]/r[m]**2).sum()*h*h
            rhs = np.abs(np.interp(sz, ss, gp))[D].sum()*h*h
            worst = max(worst, lhs/rhs)
            print("%-24s %-7s angle=%.2f  LHS/int_D|Dv| = %.3f (claim <= 11)" % (name, kind, t, lhs/rhs))
print("worst ratio:", worst)
