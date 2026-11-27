"""Referee check of Neon Theorem 29.2 on Z_N^2:
 (29.2) fresh-collision deficit lemma for 2-epoch maps V o H;
 (29.3) ncross <= 4 K_V K_H for 5 alternating epochs V1 H1 V2 H2 V3.
Intervals are arcs [l, l+len-1] mod N with endpoints l (=l_a or b_b) and r (=r_a or t_b).
"""
import random

def epoch(N, K, rnd):
    ivs = []
    for _ in range(K):
        l = rnd.randrange(N); ln = rnd.randint(1, N - 1); s = rnd.choice([1, -1])
        ivs.append((l, (l + ln - 1) % N, ln, s))
    return ivs

def disp(N, ivs):
    d = [0] * N
    for l, r, ln, s in ivs:
        for k in range(ln): d[(l + k) % N] += s
    return d

def bsets(ivs):
    B = set(); Bp = set(); Bm = set()
    for l, r, ln, s in ivs:
        B |= {l, r}
        if s == 1: Bp.add(l); Bm.add(r)
        else: Bp.add(r); Bm.add(l)
    return B, Bp, Bm

def fresh_col(N, Hiv, Viv):
    h = disp(N, Hiv); v = disp(N, Viv)
    B, _, _ = bsets(Hiv); A, _, _ = bsets(Viv)
    E = 0
    for x0 in range(N):
        cnt = {}
        for y0 in range(N):
            if y0 in B: continue
            x1 = (x0 + h[y0]) % N
            if x1 in A: continue
            r = (y0 + v[x1]) % N
            cnt[r] = cnt.get(r, 0) + 1
        E += sum(c - 1 for c in cnt.values() if c > 1)
    return E

rnd = random.Random(7)
viol = 0; tight = 0; T = 3000
for t in range(T):
    N = rnd.randint(4, 14); KH = rnd.randint(1, 4); KV = rnd.randint(1, 4)
    Hiv = epoch(N, KH, rnd); Viv = epoch(N, KV, rnd)
    # duplication bias: sometimes reuse endpoints
    if rnd.random() < 0.5 and KH >= 2:
        l, r, ln, s = Hiv[0]; Hiv[1] = (l, r, ln, rnd.choice([1, -1]))
    if rnd.random() < 0.5 and KV >= 2:
        l, r, ln, s = Viv[0]; Viv[1] = (l, r, ln, rnd.choice([1, -1]))
    E = fresh_col(N, Hiv, Viv)
    A, Ap, Am = bsets(Viv); B, Bp, Bm = bsets(Hiv)
    bound = min(4 * KV * KH - len(A) * len(B), 2 * KV * KH - len(Am) * len(Bp) - len(Ap) * len(Bm))
    if E > bound: viol += 1
    if E == bound and E > 0: tight += 1
print(f"(29.2): {T} random 2-epoch maps, violations={viol}, tight nonzero cases={tight}")

def ncross5(N, eps):
    # eps: list of ('V'|'H', ivs) in time order
    pts = [(x, y) for x in range(N) for y in range(N)]
    pos = {p: p for p in pts}
    SV = set(); SH = set()
    for kind, ivs in eps:
        bnd, _, _ = bsets(ivs); d = disp(N, ivs)
        for p in pts:
            x, y = pos[p]
            if kind == 'V':
                if x in bnd: SV.add(p)
                pos[p] = (x, (y + d[x]) % N)
            else:
                if y in bnd: SH.add(p)
                pos[p] = ((x + d[y]) % N, y)
    return len(SV & SH)

viol = 0; mx = 0.0; T = 1500
for t in range(T):
    N = rnd.randint(6, 14)
    ks = [rnd.randint(0, 3) for _ in range(5)]
    order = ['V', 'H', 'V', 'H', 'V'] if rnd.random() < 0.5 else ['H', 'V', 'H', 'V', 'H']
    eps = [(order[i], epoch(N, ks[i], rnd)) for i in range(5)]
    KV = sum(len(iv) for k, iv in eps if k == 'V'); KH = sum(len(iv) for k, iv in eps if k == 'H')
    nc = ncross5(N, eps)
    if KV * KH == 0:
        if nc > 0: viol += 1
        continue
    if nc > 4 * KV * KH: viol += 1
    mx = max(mx, nc / (4 * KV * KH))
print(f"(29.3): {T} random 5-epoch words, violations={viol}, max ncross/(4 KV KH)={mx:.4f}")
