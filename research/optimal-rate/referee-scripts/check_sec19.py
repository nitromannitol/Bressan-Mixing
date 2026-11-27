# Referee check of Neon Thm 19.3(2): #empty(T) <= TV(f)/2 and sum_y osc_x <= 2 K_V K_H.
import random
random.seed(7)
worst_a = 0.0
for _ in range(20000):
    N = random.randint(2, 12); f = [random.randint(-3 * N, 3 * N) for _ in range(N)]
    img = {(x + f[x]) % N for x in range(N)}; emp = N - len(img)
    tv = sum(abs(f[(x + 1) % N] - f[x]) for x in range(N))
    assert emp <= tv / 2, (f, emp, tv)
    if tv: worst_a = max(worst_a, emp / (tv / 2))
print('19.3(2a): max #empty/(TV/2) over 20000 random f =', round(worst_a, 4))
worst_b = 0.0
for _ in range(4000):
    N = random.randint(4, 12); KV = random.randint(0, 4); KH = random.randint(1, 4)
    steps = ['V'] * KV + ['H'] * KH; random.shuffle(steps)
    P = {(x, y): (x, y) for x in range(N) for y in range(N)}  # lifted positions
    for s in steps:
        a = random.randrange(N); l = random.randint(1, N - 1); e = random.choice([-1, 1])
        S = {(a + i) % N for i in range(l)}
        for k, (X, Y) in P.items():
            if s == 'V' and X % N in S: P[k] = (X, Y + e)
            elif s == 'H' and Y % N in S: P[k] = (X + e, Y)
    tot = sum(max(P[(x, y)][0] - x for x in range(N)) - min(P[(x, y)][0] - x for x in range(N)) for y in range(N))
    assert tot <= 2 * KV * KH, (tot, KV, KH)
    if KV * KH: worst_b = max(worst_b, tot / (2 * KV * KH))
print('19.3(2b): max sum osc/(2 K_V K_H) over 4000 random compositions =', round(worst_b, 4))
