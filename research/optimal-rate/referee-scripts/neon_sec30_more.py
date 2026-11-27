"""Referee checks of Neon §30 (half-plane words on Z^2; step = (kind, cut, sign), time order).
 (a) (30.1): E^subV(H o V) <= min(L_V L_H - |A||B|, X_row - |A^-||B^+| - |A^+||B^-|), random 2-epoch words.
 (b) (30.3): sum_{A1 x B2} (m-1)_+ <= |A1|(L_H1-|B1+|-|B1-|) + |B2|(L_V2-|A2+|-|A2-|) on Z^2, and the
     Z_N^2 interval-shift version with 2K in place of L (K up to 2N).
 (c) 30.3(1): W_C, W_X;  30.3(2): P_RED(K,M);  30.3(4b): P_6, P_13;  30.3(4a): C_row, #empty_row of W_14.
 (d) 30.3(3): P_L^end, deletion of first / last epoch.
 (e) Construct 20.1's P_2 under the blow-up of 30.1(3): E^fresh(P_2^(M)) vs X_row(P_2^(M)).
Row counts are exact: outside the computed box every row is a translation.
"""
import random
from collections import Counter

def run(word, x, y, track=False):
    hitV = hitH = False
    for k, a, s in word:
        if k == 'V':
            if x == a: hitV = True
            if x >= a: y += s
        else:
            if y == a: hitH = True
            if y >= a: x += s
    return (x, y, hitV or hitH) if track else (x, y)

def box(word):
    A = [a for k, a, s in word if k == 'V']; B = [a for k, a, s in word if k == 'H']
    LV, LH = len(A), len(B)
    return A, B, LV, LH

def row_counts(word, fresh=False):
    A, B, LV, LH = box(word)
    if not A or not B: return 0, 0, 0
    pad = 2 * LH + 10
    er = exr = ef = 0
    for y0 in range(min(B) - LV - 2, max(B) + LV + 3):
        xs = range(min(A) - LH - 2 - pad, max(A) + LH + 3 + pad)
        res = [run(word, x, y0, True) for x in xs]
        img = [r[0] for r in res]
        c = Counter(img)
        for x in range(img[0], img[-1] + 1):
            m = c.get(x, 0); er += max(0, 1 - m); exr += max(0, m - 1)
        if fresh:
            cf = Counter(r[0] for r in res if not r[2])
            ef += sum(m - 1 for m in cf.values() if m > 1)
    return er, exr, ef

def CX(word):
    C = X = VH = 0
    for i, (k1, a1, s1) in enumerate(word):
        if k1 != 'V': continue
        for (k2, a2, s2) in word[i + 1:]:
            if k2 == 'H':
                VH += 1
                if s1 == s2: C += 1
                else: X += 1
    return C, X, VH

def nc_signed(word):
    A, B, LV, LH = box(word)
    out = Counter()
    for x0 in range(min(A) - LH - 2, max(A) + LH + 3):
        for y0 in range(min(B) - LV - 2, max(B) + LV + 3):
            x, y = x0, y0; seen = set(); f = set()
            for k, a, s in word:
                if k == 'V':
                    if x == a: seen.add(s)
                    if x >= a: y += s
                else:
                    if y == a and seen:
                        f.add('VH')
                        if s in seen: f.add('C')
                        if -s in seen: f.add('X')
                    if y >= a: x += s
            for t in f: out[t] += 1
    return out

rnd = random.Random(30)
# (a)
viol = tight = 0
for t in range(600):
    V = [('V', rnd.randint(-3, 3), rnd.choice([1, -1])) for _ in range(rnd.randint(1, 5))]
    H = [('H', rnd.randint(-3, 3), rnd.choice([1, -1])) for _ in range(rnd.randint(1, 5))]
    w = V + H
    A = {a for k, a, s in V}
    vjump = Counter(); [vjump.update({a: s}) for k, a, s in V]
    Ap = {a for a in A if vjump[a] > 0}; Am = {a for a in A if vjump[a] < 0}
    B = {b for k, b, s in H}; Bp = {b for k, b, s in H if s == 1}; Bm = {b for k, b, s in H if s == -1}
    E = 0
    for y0 in range(-12, 13):
        c = Counter(run(w, x, y0)[0] for x in range(-30, 31) if x not in A)
        E += sum(m - 1 for m in c.values() if m > 1)
    C, X, VH = CX(w)
    bd = min(len(V) * len(H) - len(A) * len(B), X - len(Am) * len(Bp) - len(Ap) * len(Bm))
    viol += E > bd; tight += (E == bd and E > 0)
print(f"(a) (30.1): 600 random 2-epoch words: violations={viol}, tight nonzero={tight}")

# (b) Z^2
viol = tight = 0
for t in range(600):
    H1 = [(rnd.randint(-3, 3), rnd.choice([1, -1])) for _ in range(rnd.randint(1, 5))]
    V2 = [(rnd.randint(-3, 3), rnd.choice([1, -1])) for _ in range(rnd.randint(1, 5))]
    h = lambda y: sum(s for b, s in H1 if y >= b)
    v = lambda x: sum(s for a, s in V2 if x >= a)
    B1 = {b for b, s in H1}; A2 = {a for a, s in V2}
    A1 = set(rnd.sample(range(-6, 7), rnd.randint(1, 6))); B2 = set(rnd.sample(range(-6, 7), rnd.randint(1, 6)))
    S = 0
    for a in A1:
        c = Counter()
        for y in range(-30, 31):
            if y in B1: continue
            xp = a + h(y)
            if xp in A2: continue
            c[y + v(xp)] += 1
        S += sum(max(0, c[b] - 1) for b in B2)
    bd = len(A1) * (len(H1) - len({b for b, s in H1 if s == 1}) - len({b for b, s in H1 if s == -1})) \
        + len(B2) * (len(V2) - len({a for a, s in V2 if s == 1}) - len({a for a, s in V2 if s == -1}))
    viol += S > bd; tight += (S == bd and S > 0)
print(f"(b) (30.3) on Z^2: 600 random cores: violations={viol}, tight nonzero={tight}")
# (b) torus
viol = tight = 0
for t in range(1500):
    N = rnd.randint(2, 8)
    def ep(K):
        out = []
        for _ in range(K):
            l = rnd.randrange(N); ln = rnd.randint(1, N - 1); out.append((l, (l + ln) % N, ln, rnd.choice([1, -1])))
        return out
    H1 = ep(rnd.randint(1, 2 * N)); V2 = ep(rnd.randint(1, 2 * N))
    def disp(ivs):
        d = [0] * N
        for l, r, ln, s in ivs:
            for k in range(ln): d[(l + k) % N] += s
        return d
    def bsets(ivs):
        Bp = set(); Bm = set()
        for l, r, ln, s in ivs:
            if s == 1: Bp.add(l); Bm.add(r)
            else: Bp.add(r); Bm.add(l)
        return Bp | Bm, Bp, Bm
    h = disp(H1); v = disp(V2)
    B1, B1p, B1m = bsets(H1); A2, A2p, A2m = bsets(V2)
    A1 = set(rnd.sample(range(N), rnd.randint(1, N))); B2 = set(rnd.sample(range(N), rnd.randint(1, N)))
    S = 0
    for a in A1:
        c = Counter()
        for y in range(N):
            if y in B1: continue
            xp = (a + h[y]) % N
            if xp in A2: continue
            c[(y + v[xp]) % N] += 1
        S += sum(max(0, c[b] - 1) for b in B2)
    bd = len(A1) * (2 * len(H1) - len(B1p) - len(B1m)) + len(B2) * (2 * len(V2) - len(A2p) - len(A2m))
    viol += S > bd; tight += (S == bd and S > 0)
print(f"(b) (30.3) on Z_N^2, K up to 2N: 1500 random cores: violations={viol}, tight nonzero={tight}")

# (c)
def rl(s):  # right-to-left list -> time order
    return list(reversed(s))
WC = rl([('H', 4, -1), ('V', 0, 1), ('H', -2, -1), ('V', -3, -1), ('H', -1, 1), ('H', -1, 1), ('V', -4, -1), ('H', 1, 1)])
WX = rl([('V', -2, -1), ('H', 0, 1), ('H', 1, 1), ('V', 2, -1), ('V', -2, 1), ('V', 0, 1), ('H', 1, -1), ('V', -2, -1)])
for nm, w in [('W_C', WC), ('W_X', WX)]:
    C, X, VH = CX(w); o = nc_signed(w)
    print(f"(c) {nm}: C_row={C} X_row={X} VH={VH}; nc_C={o['C']} nc_X={o['X']} nc_VH={o['VH']}")
for K, M in [(2, 2), (3, 2), (4, 3), (5, 3)]:
    w = [('V', i, 1) for i in range(1, K + 1)] + [('H', 0, -1)] * K + [('V', 1, 1)] * M + [('H', i, -1) for i in range(1, M)]
    C, X, VH = CX(w); o = nc_signed(w)
    print(f"(c) P_RED({K},{M}): nc_VH={o['VH']} (claim {K + 2*K*(M-1)}), VH={VH} (claim {K*K + K*(M-1) + M*(M-1)})")
P6 = rl([('H', 0, 1), ('V', 1, -1), ('V', 2, -1), ('H', 1, 1), ('V', 1, -1), ('H', 1, 1), ('H', 2, 1), ('V', 0, 1)])
P13 = rl([('H', 0, 1)] + [('V', i, -1) for i in (1, 2, 3, 4)] + [('H', 2, 1), ('V', 1, -1), ('V', 3, -1)]
         + [('H', i, 1) for i in (1, 2, 4, 5)] + [('V', 0, 1)])
for nm, w, cl in [('P_6', P6, (7, 8)), ('P_13', P13, (11, 14))]:
    C, X, VH = CX(w); o = nc_signed(w)
    print(f"(c) {nm}: nc_VH={o['VH']} VH={VH} (claim {cl})")
W14 = rl([('H', -3, 1), ('V', 0, 1), ('H', -3, 1), ('V', -2, -1), ('V', -2, -1), ('H', -2, 1), ('V', -3, -1), ('V', 3, -1),
          ('H', -3, 1), ('H', -2, 1), ('V', 2, -1), ('V', -4, 1), ('V', -4, 1), ('H', -3, 1)])
C, X, VH = CX(W14); er, exr, _ = row_counts(W14)
print(f"(c) W_14: C_row={C} (claim 11), #empty_row={er} (claim 6), #excess_row={exr}, X_row={X}")

# (d)
def Pend(L):
    Bq = 2 * L; D = 10 * L * L + 20
    V1 = [('V', 1, -1)]
    H1 = [('H', s * Bq, 1) for s in range(1, L + 1) for _ in range(4)]
    V2 = [('V', 4 * s - 1, -1) for s in range(1, L + 1) for _ in range(Bq)] + \
         [st for j in range(L) for st in (('V', -D + 2 * j, 1), ('V', -D + 2 * j + 1, -1))]
    H2 = [st for j in range(L) for st in (('H', 2 * j, -1), ('H', 2 * j + 1, 1))] + \
         [('H', -D + 4 * s - 1, 1) for s in range(1, L + 1) for _ in range(Bq)]
    V3 = [('V', -D + s * Bq, -1) for s in range(1, L + 1) for _ in range(4)]
    H3 = [('H', -D + 1, 1)]
    return V1, H1, V2, H2, V3, H3
for L in [2, 3]:
    V1, H1, V2, H2, V3, H3 = Pend(L)
    full = V1 + H1 + V2 + H2 + V3 + H3
    e_full = row_counts(full)[0]; e_noV1 = row_counts(H1 + V2 + H2 + V3 + H3)[0]; e_noH3 = row_counts(V1 + H1 + V2 + H2 + V3)[0]
    C_full = CX(full)[0]; C_noV1 = CX(H1 + V2 + H2 + V3 + H3)[0]; C_noH3 = CX(V1 + H1 + V2 + H2 + V3)[0]
    print(f"(d) P_L^end L={L}: #empty_row={e_full} C_row={C_full}; delete V1: d#empty={e_full - e_noV1} (claim {L*L}) dC={C_full - C_noV1} (claim {L}); "
          f"delete H3: d#empty={e_full - e_noH3} (claim {L*L}) dC={C_full - C_noH3} (claim {L})")

# (e)
P2 = [('V', 0, -1), ('H', 0, -1), ('H', 0, -1), ('V', -1, 1), ('V', -1, 1), ('H', 1, 1)]
for M in [1, 2, 3, 4, 5]:
    w = [(k, M * a, s) for k, a, s in P2 for _ in range(M)]
    er, exr, ef = row_counts(w, fresh=True); C, X, VH = CX(w)
    print(f"(e) P_2^({M}): #empty_row={er} C_row={C}; #excess_row={exr} (=2M^2) E_fresh={ef} X_row={X} VH={VH}; E_fresh > X_row: {ef > X}")
