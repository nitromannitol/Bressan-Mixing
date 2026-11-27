# Referee test of Neon Thm 20.2(2)(b): is  int_Q |D b^{VH}|_F <= int_Q |D b|_F  (constant 1)?
# b = grad^perp psi, psi(x,y) = g(x/s) g(y/s) a bump of width s inside the square Q = [0,R]^2,
# b^{VH} = (mean_x b_1 (y), mean_y b_2 (x)).  Computed on a grid (scale-invariant quantities).
import math
def run(R, s, n):
    h = R / n
    g = lambda X: math.sin(math.pi * X) ** 2 if 0 <= X <= 1 else 0.0
    g1 = lambda X: math.pi * math.sin(2 * math.pi * X) if 0 <= X <= 1 else 0.0
    g2 = lambda X: 2 * math.pi ** 2 * math.cos(2 * math.pi * X) if 0 <= X <= 1 else 0.0
    xs = [(i + 0.5) * h for i in range(n)]
    G = [g(x / s) for x in xs]; G1 = [g1(x / s) / s for x in xs]; G2 = [g2(x / s) / s ** 2 for x in xs]
    # psi = G(x)G(y); b1 = -psi_y, b2 = psi_x; d_x b1 = -G1(x)G1(y), d_y b1 = -G(x)G2(y), d_x b2 = G2(x)G(y), d_y b2 = G1(x)G1(y)
    rhs = 0.0
    for i in range(n):
        for j in range(n):
            a = G1[i] * G1[j]; bb = G[i] * G2[j]; c = G2[i] * G[j]
            rhs += math.sqrt(2 * a * a + bb * bb + c * c) * h * h
    mG = sum(G) * h / R                     # mean over [0,R] of G
    F = [-mG * G2[j] for j in range(n)]     # d_y of mean_x b1 = -mean_x(G) G2(y)
    Gx = [G2[i] * mG for i in range(n)]     # d_x of mean_y b2 = G2(x) mean_y(G)
    lhs = sum(math.sqrt(F[j] ** 2 + Gx[i] ** 2) for i in range(n) for j in range(n)) * h * h
    return lhs, rhs
for (R, s, n) in [(1.0, 1.0, 400), (1.0, 0.25, 800), (1.0, 0.1, 1000), (1.0, 0.05, 1600)]:
    l, r = run(R, s, n)
    print('s/R=%.2f: int|D b^VH| = %.4f, int|D b| = %.4f, ratio = %.4f' % (s / R, l, r, l / r))
