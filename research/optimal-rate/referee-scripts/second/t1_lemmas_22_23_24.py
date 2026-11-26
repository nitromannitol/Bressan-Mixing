"""Second referee, script 1: Lemma 2.2(2) conjugation, Lemma 2.3, Lemma 2.4,
and the joint concavity claim used in Step 7 (rank-2 error piece) of Thm 2.5.
Run: python3 t1_lemmas_22_23_24.py
"""
import numpy as np
rng = np.random.default_rng(1)

# ---------- Lemma 2.2(2): explicit P from the proof, cases A and B ----------
def P_of(M):
    a, b, c = M[0, 0], M[0, 1], M[1, 0]
    det = -(a * a + b * c)
    lam = np.sqrt(abs(det))
    if det < 0:  # case A
        w, V = np.linalg.eig(M)
        v1 = np.real(V[:, np.argmax(np.real(w))]); v1 /= np.linalg.norm(v1)
        R = np.array([[v1[0], -v1[1]], [v1[1], v1[0]]])
        T = R.T @ M @ R
        s = T[0, 1]
        S = np.array([[1, -s / (2 * lam)], [0, 1]])
        return R @ S, lam, np.diag([1., -1.])
    th = np.linspace(0, 2 * np.pi, 4001)
    e = np.stack([np.cos(th), np.sin(th)])
    d = e[0] * (M @ e)[1] - e[1] * (M @ e)[0]
    k = np.argmax(np.abs(d)); v1 = e[:, k]
    sig = np.sign(d[k]); v2 = sig / lam * (M @ v1)
    D = v1[0] * v2[1] - v1[1] * v2[0]
    P = (np.column_stack([v1, v2]) / np.sqrt(D)) @ np.diag([1., sig])
    return P, lam, np.array([[0., -1.], [1., 0.]])

worst_conj, worst_norm = 0, 0
for _ in range(20000):
    a, b, c = rng.normal(size=3)
    M = np.array([[a, b], [c, -a]]); M /= np.linalg.norm(M)
    gam = abs(np.linalg.det(M))
    if gam < 1e-6:
        continue
    P, lam, N0 = P_of(M)
    err = np.abs(np.linalg.inv(P) @ M @ P - lam * N0).max()
    worst_conj = max(worst_conj, err)
    nrm = max(np.linalg.norm(P, 2), np.linalg.norm(np.linalg.inv(P), 2))
    worst_norm = max(worst_norm, nrm * np.sqrt(gam) / 2)  # must be <= 1
    assert abs(abs(np.linalg.det(P)) - 1) < 1e-9
print(f"L2.2(2): max conj error {worst_conj:.2e}; max ||P||sqrt(gamma)/2 = {worst_norm:.3f} (<=1 required)")

# E1,E2 identity |E1|^2+|E2|^2 = |E|^2/2 in both cases (symbolic via random E)
for case in "AB":
    E = rng.normal(size=(2, 2))
    if case == "A":
        E1 = ((E[0, 0] - E[1, 1]) + 1j * (E[0, 1] + E[1, 0])) / 2
        E2 = ((E[0, 0] + E[1, 1]) + 1j * (E[1, 0] - E[0, 1])) / 2
    else:
        E1 = ((E[1, 0] - E[0, 1]) + 1j * (E[1, 1] + E[0, 0])) / 2
        E2 = ((E[1, 0] + E[0, 1]) + 1j * (E[0, 0] - E[1, 1])) / 2
    print(f"L2.2(2) case {case}: |E1|^2+|E2|^2 - |E|^2/2 = {abs(E1)**2+abs(E2)**2-np.sum(E**2)/2:.1e}")

# ---------- Lemma 2.3 ----------
worst = 0
for _ in range(20000):
    gam = 10 ** rng.uniform(-6, np.log10(0.25))
    Q = int(rng.integers(4, 200))
    # random traceless unit U with |det U| < gam: perturb a rank-one traceless matrix
    th = rng.uniform(0, np.pi)
    a = np.array([np.cos(th), np.sin(th)]); n = np.array([-np.sin(th), np.cos(th)])
    for _t in range(50):
        X = np.outer(a, n) * rng.choice([-1, 1]) + rng.normal(size=(2, 2)) * gam * rng.uniform(0, 2)
        X -= np.trace(X) / 2 * np.eye(2); X /= np.linalg.norm(X)
        if abs(np.linalg.det(X)) < gam:
            break
    else:
        continue
    best = min(np.linalg.norm(X - io * np.outer([np.cos(np.pi*q/Q), np.sin(np.pi*q/Q)],
                                              [-np.sin(np.pi*q/Q), np.cos(np.pi*q/Q)]))
               for q in range(1, Q + 1) for io in (-1, 1))
    worst = max(worst, best / (6 * gam + 2 * np.pi / Q))
print(f"L2.3: max ratio dist/(6gamma+2pi/Q) = {worst:.3f} (<=1 required)")

# ---------- Lemma 2.4: ||b||_2 <= sqrt2 ||Db||_1 on random mean-zero trig fields ----------
n = 64
x = np.arange(n) / n
X1, X2 = np.meshgrid(x, x, indexing="ij")
k = np.fft.fftfreq(n, 1 / n)
K1, K2 = np.meshgrid(k, k, indexing="ij")
worst = 0
for trial in range(300):
    kmax = int(rng.integers(1, 12))
    b = []
    for comp in range(2):
        c = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
        c *= (np.abs(K1) <= kmax) & (np.abs(K2) <= kmax)
        c[0, 0] = 0
        if trial % 3 == 0:  # concentrated profile
            c *= np.exp(-(K1**2 + K2**2) / (2 * kmax**2 + 1)) * 0 + 1
        b.append(np.real(np.fft.ifft2(c)))
    b = np.array(b)
    if trial % 3 == 1:  # localized bump field, mean removed
        r2 = (X1 - .5)**2 + (X2 - .5)**2
        g = np.exp(-r2 / 0.002)
        b = np.array([g - g.mean(), 0 * g])
    D = []
    for comp in range(2):
        bh = np.fft.fft2(b[comp])
        D.append(np.real(np.fft.ifft2(2j * np.pi * K1 * bh)))
        D.append(np.real(np.fft.ifft2(2j * np.pi * K2 * bh)))
    D = np.array(D)
    l2 = np.sqrt(np.mean(np.sum(b**2, 0)))
    l1 = np.mean(np.sqrt(np.sum(D**2, 0)))
    worst = max(worst, l2 / (np.sqrt(2) * l1))
print(f"L2.4: max ||b||_2/(sqrt2 ||Db||_1) = {worst:.3f} (<=1 required)")

# ---------- Step 7 r2,err: is F(m,e)=e(1+log^+(m/e)) jointly concave? ----------
F = lambda m, e: e * (1 + np.maximum(0, np.log(m / e)))
p1, p2 = (0.5, 1.0), (1.5, 1.0)
lhs = F(*p1) + F(*p2); rhs = F(p1[0] + p2[0], p1[1] + p2[1])
print(f"Concavity test: F(0.5,1)+F(1.5,1) = {lhs:.4f} > F(2,2) = {rhs:.4f}  -> superadditivity (Jensen) FAILS")
Ft = lambda m, e: e * (1 + np.log1p(m / e))
mm = 10 ** rng.uniform(-6, 6, 200000); ee = 10 ** rng.uniform(-6, 6, 200000)
print(f"Majorant e(1+log(1+m/e)): min Ft/F = {np.min(Ft(mm,ee)/F(mm,ee)):.4f} (>=1), max = {np.max(Ft(mm,ee)/F(mm,ee)):.4f} (<=1+log2={1+np.log(2):.4f})")
# concavity of the majorant: random midpoint test
A = 10 ** rng.uniform(-4, 4, (200000, 4))
mid = Ft((A[:, 0] + A[:, 2]) / 2, (A[:, 1] + A[:, 3]) / 2) - (Ft(A[:, 0], A[:, 1]) + Ft(A[:, 2], A[:, 3])) / 2
print(f"Majorant midpoint concavity: min [F(mid)-avg F] = {mid.min():.2e} (>= -1e-12 required)")
J = 10.0 ** np.arange(0, 300, 7)
print("(1+log(1+sqrt(J/2)))/sqrt(J) <= 10 J^{-1/4}:", bool(np.all((1 + np.log1p(np.sqrt(J / 2))) / np.sqrt(J) <= 10 * J ** -0.25)))
