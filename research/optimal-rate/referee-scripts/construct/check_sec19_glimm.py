"""Referee check of Construct Theorem 19.1(1b), 19.1(2a) and 19.2 (random words).

C_ab = (<x|(x)<1|) P_{>.}[.,.] P_{(.)} [.,.] P_{<.} (|1>(x)|y0>) from Construct eq. (18.12).
Interval shifts on Z_N^2: ('V', I, k): (x,y)->(x,y+k) if x in I;  ('H', J, k): (x,y)->(x+k,y) if y in J.
"""
import random, sys

def apply(op, vec, N):
    kind, S, k = op
    out = {}
    for (x, y), c in vec.items():
        if kind == 'V' and x in S: y = (y + k) % N
        elif kind == 'H' and y in S: x = (x + k) % N
        elif kind == 'Tx': x = (x + k) % N
        elif kind == 'Ty': y = (y + k) % N
        out[(x, y)] = out.get((x, y), 0) + c
    return out

def comm(A, B, vec, N):
    a = apply(A, apply(B, vec, N), N); b = apply(B, apply(A, vec, N), N)
    for s, c in b.items(): a[s] = a.get(s, 0) - c
    return {s: c for s, c in a.items() if c != 0}

def Cnorm(ops, a, b, N):
    tot = 0
    for y0 in range(N):
        vec = {(x, y0): 1 for x in range(N)}
        if a < b:
            for op in ops[:a]: vec = apply(op, vec, N)
            vec = comm(('Tx', None, -1), ops[a], vec, N)
            for op in ops[a+1:b]: vec = apply(op, vec, N)
            vec = comm(ops[b], ('Ty', None, 1), vec, N)
            for op in ops[b+1:]: vec = apply(op, vec, N)
        else:
            for op in ops[:b]: vec = apply(op, vec, N)
            vec = comm(ops[b], ('Ty', None, 1), vec, N)
            for op in ops[b+1:a]: vec = apply(op, vec, N)
            vec = comm(('Tx', None, -1), ops[a], vec, N)
            for op in ops[a+1:]: vec = apply(op, vec, N)
        proj = {}
        for (x, y), c in vec.items(): proj[x] = proj.get(x, 0) + c
        tot += sum(abs(c) for c in proj.values())
    return tot

def empties(ops, N):
    cnt = 0
    for y0 in range(N):
        hit = set()
        for x0 in range(N):
            v = {(x0, y0): 1}
            for op in ops: v = apply(op, v, N)
            (xf, _), = v.keys(); hit.add(xf)
        cnt += N - len(hit)
    return cnt

# --- 19.1(1b): Neon discrete unstacking cascade, pair (V1[j], H2)
for L in [2, 3]:
    B = 2 * L; N = 2 * L * L + 12
    ops = [('V', {2 * j + 2}, 1) for j in range(L)]
    for s in range(1, L): ops += [('H', set(range(2 * s + 4, 2 * L + 6)), 1)] * B
    for s in range(L): ops += [('V', set(range(s * B + 2, L * B + 4)), -1)] * 2
    pre = empties(ops, N)
    ops.append(('H', {3}, 1))
    post = empties(ops, N)
    b = len(ops) - 1
    cs = [Cnorm(ops, j, b, N) for j in range(L)]
    print(f"19.1(1b) L={L} N={N}: #empty {pre}->{post} (jump {post-pre} >= L^2={L*L}); ||C_(V1[j],H2)||_1 = {cs} (claim 8(L+1)={8*(L+1)})")

# --- 19.1(2a): unit-step Rot90, min over V0 x H2 pairs
for L in [2, 3]:
    R = 2 * L; N = 12 * L + 16; W = N // 2; x0 = y0 = 4
    ops = [('V', set(range(x0 + 1, x0 + 1 + W)), 1)] * R
    ops += [('H', set(range(y0 + j, y0 + L + R + 4)), 1) for j in range(1, L)]
    ops += [('V', set(range(x0 + j, x0 + L + R + 4)), -1) for j in range(1, L)]
    h0 = len(ops)
    ops += [('H', set(range(y0 + 1, y0 + 1 + W)), 1)] * R
    vals = [Cnorm(ops, a, h0 + bb, N) for a in range(R) for bb in range(R)]
    print(f"19.1(2a) L={L} N={N}: min ||C_ab||_1 over V0xH2 = {min(vals)} (claim >= 4(L-1)={4*(L-1)}); sum/4 = {sum(vals)/4} vs 4KVKH = {4*(3*L-1)**2}")

# --- 19.2: random half-plane words on a large window (emulating Z^2)
def hp_run(word, pts):
    out = []
    for (x, y) in pts:
        for kind, a, s in word:
            if kind == 'V' and x >= a: y += s
            elif kind == 'H' and y >= a: x += s
        out.append((x, y))
    return out

def counts(word, R0=30):
    # rows: y0 in [-R0,R0], x0 in [-R0-40, R0+40]; count empty/excess in x-window where asymptotic translation holds
    emp = exc = 0
    for y0 in range(-R0, R0 + 1):
        xs = list(range(-R0 - 60, R0 + 61))
        img = [p[0] for p in hp_run(word, [(x, y0) for x in xs])]
        lo, hi = img[0], img[-1]
        from collections import Counter
        c = Counter(img)
        for x in range(lo + 20, hi - 19):
            m = c.get(x, 0); emp += max(0, 1 - m); exc += max(0, m - 1)
    Crow = Xrow = 0
    for i, (k1, a1, s1) in enumerate(word):
        if k1 != 'V': continue
        for (k2, a2, s2) in word[i + 1:]:
            if k2 != 'H': continue
            if s1 == s2: Crow += 1
            else: Xrow += 1
    return emp, exc, Crow, Xrow

random.seed(1)
viol = {'19.5': 0, '19.7': 0, '19.8': 0}
for trial in range(120):
    m = 10
    kinds = random.choice([['V+', 'V-', 'H+', 'H-'], ['V+', 'V-', 'H+'], ['V-', 'H+', 'H-'], ['V+', 'H+', 'H-'], ['V+', 'V-', 'H-']])
    word = []
    for _ in range(m):
        t = random.choice(kinds)
        word.append((t[0], random.randint(-4, 4), 1 if t[1] == '+' else -1))
    emp, exc, C, X = counts(word)
    if emp - exc != C - X: viol['19.5'] += 1
    if len(kinds) == 3 and emp > C: viol['19.7'] += 1
for trial in range(60):
    Rw = [(random.choice(['V', 'H']), random.randint(-4, 4), 0) for _ in range(5)]
    Rw = [(k, a, 1 if k == 'V' else -1) for k, a, _ in Rw]       # RED: V+, H-
    Bw = [(random.choice(['V', 'H']), random.randint(-4, 4), 0) for _ in range(5)]
    Bw = [(k, a, -1 if k == 'V' else 1) for k, a, _ in Bw]       # BLUE: V-, H+
    word = Rw + Bw   # R first, then B: B o R
    emp, exc, C, X = counts(word)
    LVR = sum(1 for k, a, s in Rw if k == 'V'); LHB = sum(1 for k, a, s in Bw if k == 'H')
    if emp > LVR * LHB: viol['19.8'] += 1
print("19.2 random-word violations:", viol)
