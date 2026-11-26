"""Second referee, script 4: Lemma 2.1(3), line 90 says the dyadic Calderon-Zygmund
stopping procedure "terminates in finitely many" squares. For a smooth radial g whose
level set {|g| = lambda} is a circle, new stopping squares appear at every depth, so the
family is countably infinite in general (harmless for the proof).
Run: python3 t4_cz_stopping_count.py
"""
import numpy as np

lam = 1.0
C = (0.3141, 0.2718); R1 = 0.37   # off-grid disk: {g > lam} = B_{R1}(C)
def g(x, y):  # smooth radial about C, g = 2 lam for r<R1-0.05, 0 for r>R1+0.05, g = lam at r = R1
    r = np.hypot(x - C[0], y - C[1])
    t = np.clip((r - (R1 - 0.05)) / 0.1, 0, 1)
    return 2 * lam * (1 - (3 * t**2 - 2 * t**3))

gx, gw = np.polynomial.legendre.leggauss(8)
def avg(x0, y0, s):  # average of |g| over [x0,x0+s]x[y0,y0+s], 8x8 Gauss rule
    X = x0 + s * (gx + 1) / 2; Y = y0 + s * (gx + 1) / 2
    XX, YY = np.meshgrid(X, Y, indexing="ij")
    return np.sum(np.outer(gw, gw) * np.abs(g(XX, YY))) / 4

# start: one square of side 8 (average <= lam), quadrisect squares with avg <= lam
active = [(-4.0, -4.0, 8.0)]
counts = []
for depth in range(1, 14):
    new_active, stopped = [], 0
    for (x0, y0, s) in active:
        h = s / 2
        for (a, b) in [(x0, y0), (x0 + h, y0), (x0, y0 + h), (x0 + h, y0 + h)]:
            m = avg(a, b, h)
            if m > lam:
                stopped += 1
            elif np.hypot(a + h / 2 - C[0], b + h / 2 - C[1]) - h / np.sqrt(2) < R1:  # must meet {g > lam} to have stopping children
                new_active.append((a, b, h))
    counts.append(stopped)
    active = new_active
print("stopping squares created at depth 1..13:", counts)
print("new stopping squares keep appearing at every depth -> infinitely many in the limit"
      if all(c > 0 for c in counts[3:]) else "procedure stops")
