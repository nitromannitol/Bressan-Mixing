# Referee check of construct §17: Z_8^2 row-jump witness (Thm 17.3(3b)),
# brute-force K_V(K_V+1) bound on small tori, and eta_eff values (17.5).
import math, random, itertools
def compose(steps, N):
    # X as dict point->point; steps applied in order
    X = {(x, y): (x, y) for x in range(N) for y in range(N)}
    for kind, S, e in steps:
        for p, (x, y) in X.items():
            if kind == 'V' and x in S: X[p] = (x, (y + e) % N)
            elif kind == 'H' and y in S: X[p] = ((x + e) % N, y)
    return X
def colors(X, N):
    c = {}
    for (x0, y0), q in X.items(): c[q] = y0
    return c
def J(c, N, y): return sum(c[(x, y)] != c[((x + 1) % N, y)] for x in range(N))
N = 8
X = compose([('V', set(range(2, 4)), 1), ('H', {1}, 4), ('V', set(range(1, 5)), 1)], N)
c = colors(X, N)
print('Z_8 row y=1 colors:', [c[(x, 1)] for x in range(N)], ' J(1) =', J(c, N, 1))
random.seed(1)
worst = {}
for trial in range(3000):
    N = random.choice([6, 8, 10, 12]); KV = random.randint(1, 4); steps = []
    for k in range(KV):
        for _ in range(random.randint(0, 4)):
            a = random.randrange(N); l = random.randint(1, N - 1)
            steps.append(('H', {(a + i) % N for i in range(l)}, random.choice([-1, 1]) * random.randint(1, N - 1)))
        a = random.randrange(N); l = random.randint(1, N - 1)
        steps.append(('V', {(a + i) % N for i in range(l)}, random.choice([-1, 1])))
    c = colors(compose(steps, N), N)
    m = max(J(c, N, y) for y in range(N))
    worst[KV] = max(worst.get(KV, 0), m)
    assert m <= KV * (KV + 1), (KV, m)
print('max row jumps found by K_V:', dict(sorted(worst.items())), ' bound K_V(K_V+1):', {k: k*(k+1) for k in sorted(worst)})
for d in [1/32, 1e-3, 1e-6, 1e-8, 1e-10]:
    print('eta_eff(%.0e) = %.3g' % (d, 0.25 * math.exp(-d ** -0.5 / (2 * math.log(1 / d) ** 2))))
