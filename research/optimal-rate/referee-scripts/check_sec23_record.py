# Independent check of Neon Thm 23.1(1) in 1D: for a degree-1 circle map with lift F,
#   TV(F_# Leb, Leb) <= int_R (F' - 1)_+ ,  R = record set {F(x) = max_{t<=x} F(t)},
# and int_R (F'-1)_+ - int_R (1-F')_+ = |E_sun|.
import math, random
random.seed(3)
n = 200000
worst = 0.0; idmax = 0.0
for trial in range(40):
    K = random.randint(1, 6); amps = [random.uniform(-0.4, 0.4) for _ in range(K)]
    phs = [random.uniform(0, 2 * math.pi) for _ in range(K)]
    F = lambda x: x + sum(a * math.sin(2 * math.pi * (k + 1) * x + p) / (1 + 0.0 * k) for k, (a, p) in enumerate(zip(amps, phs)))
    xs = [(i + 0.5) / n for i in range(n)]
    # lift on [-1, 1) to get the running max correct on [0,1)
    pre = [F(-1 + (i + 0.5) / n) for i in range(n)]
    M = max(pre)
    vals = [F(x) for x in xs]
    rec = []
    for v in vals:
        if v >= M: M = v; rec.append(True)
        else: rec.append(False)
    dF = [(F(x + 0.5 / n) - F(x - 0.5 / n)) * n for x in xs]
    Jp = sum(max(d - 1, 0) for d, r in zip(dF, rec) if r) / n
    Jm = sum(max(1 - d, 0) for d, r in zip(dF, rec) if r) / n
    Esun = rec.count(False) / n
    bins = 2000; h = [0] * bins
    for v in vals: h[int((v % 1.0) * bins) % bins] += 1
    TV = sum(max(1 - c * bins / n, 0) for c in h) / bins
    worst = max(worst, TV - Jp); idmax = max(idmax, abs(Jp - Jm - Esun))
print('max (TV - int_R (F-1)_+) over 40 random folding maps = %.2e (should be <= ~0)' % worst)
print('max |int_R(F-1)_+ - int_R(1-F)_+ - |E_sun|| = %.2e' % idmax)
