"""Figure 1 of "Mixing by turns and shears in two directions": the graphs F_i and G_j.

Run from this folder with python3 crossings.py. The script builds, with exact
rational arithmetic, the graphs F_i and G_j of Section 4 for the composition of
four translations of half-planes below by the greedy construction of the paper,
checks the equations (9), and writes crossings.tex (TikZ).
"""

from fractions import Fraction as Fr

ETA = Fr(1, 5)
# time: (axis, cut, displacement); vertical shifts at times 1 and 3,
# horizontal shifts at times 2 and 4
WORD = {1: ('v', Fr(0), Fr(-1, 2)), 2: ('h', Fr(0), Fr(1, 2)),
        3: ('v', Fr(3, 2), Fr(-1, 2)), 4: ('h', Fr(3, 2), Fr(1, 2))}
U_RANGE = (Fr(-3, 2), Fr(5, 2))
V_RANGE = (Fr(-1, 2), Fr(15, 4))


def ramp(t):
    return min(Fr(1), max(Fr(0), t / ETA))


class Graph:
    def __init__(self, base):
        self.base, self.terms = base, []

    def __call__(self, t):
        return self.base + sum(c * ramp(t - p) for c, p in self.terms)

    def kinks(self):
        return sorted({p for _, p in self.terms} | {p + ETA for _, p in self.terms})


def crossing(F, G):
    """The point (u, v) with u = F(v) and v = G(u), by exact search on kinks."""
    psi = lambda v: v - G(F(v))
    pts = set(F.kinks())
    fk = [V_RANGE[0] - 10] + F.kinks() + [V_RANGE[1] + 10]
    for kv in G.kinks():
        for p, q in zip(fk, fk[1:]):
            if F(p) != F(q) and min(F(p), F(q)) <= kv <= max(F(p), F(q)):
                pts.add(p + (kv - F(p)) * (q - p) / (F(q) - F(p)))
    pts = sorted(pts | {V_RANGE[0] - 10, V_RANGE[1] + 10})
    for p, q in zip(pts, pts[1:]):
        if psi(p) <= 0 <= psi(q):
            v = p - psi(p) * (q - p) / (psi(q) - psi(p))
            return F(v), v
    raise AssertionError


def build():
    Iv = [k for k in WORD if WORD[k][0] == 'v']
    Ih = [k for k in WORD if WORD[k][0] == 'h']
    C = {(i, j): abs(WORD[j][2]) + (WORD[j][2] if j < i else 0) for i in Iv for j in Ih}
    D = {(j, i): abs(WORD[i][2]) - (WORD[i][2] if i < j else 0) for i in Iv for j in Ih}
    F = {i: Graph(WORD[i][1]) for i in Iv}
    G = {j: Graph(WORD[j][1]) for j in Ih}
    rec = {}
    while len(rec) < len(Iv) * len(Ih):
        (v0, u0), i, j = min(((crossing(F[i], G[j])[::-1]), i, j)
                             for i in Iv for j in Ih if (i, j) not in rec)
        rec[(i, j)] = (u0, v0)
        F[i].terms.append((-C[(i, j)], v0))
        G[j].terms.append((D[(j, i)], u0))
    for (i, j), (u, v) in rec.items():
        assert F[i](v) == u and G[j](u) == v, 'crossing equations (7)'
        assert crossing(F[i], G[j]) == (u, v)
    assert all(C[k] > 0 for k in C) and all(D[k] > 0 for k in D)
    return F, G, rec


def tikz(F, G, rec):
    def num(x):
        return f'{float(x):.4f}'.rstrip('0').rstrip('.')
    out = ['% Written by crossings.py: the graphs u=F_i(v) (blue) and',
           '% v=G_j(u) (orange) of Section 4 for vertical translations of half-planes',
           '% at the times 1, 3 and horizontal ones at the times 2, 4, with the ramp of',
           f'% width eta={ETA}. Each F_i meets each G_j at the start of a ramp of both.',
           r'\begin{tikzpicture}[x=0.88cm,y=0.88cm]',
           r'  \definecolor{fblue}{HTML}{2F5F98}',
           r'  \definecolor{gorange}{HTML}{C0622B}']
    for i, f in F.items():
        vs = [V_RANGE[0]] + [v for v in f.kinks() if V_RANGE[0] < v < V_RANGE[1]] + [V_RANGE[1]]
        pts = ' -- '.join(f'({num(f(v))},{num(v)})' for v in vs)
        out.append(rf'  \draw[fblue,line width=0.9pt] {pts};')
        out.append(rf'  \node[fblue,above] at ({num(f(V_RANGE[1]))},{num(V_RANGE[1])}) {{$F_{i}$}};')
    for j, g in G.items():
        us = [U_RANGE[0]] + [u for u in g.kinks() if U_RANGE[0] < u < U_RANGE[1]] + [U_RANGE[1]]
        pts = ' -- '.join(f'({num(u)},{num(g(u))})' for u in us)
        out.append(rf'  \draw[gorange,line width=0.9pt] {pts};')
        out.append(rf'  \node[gorange,right] at ({num(U_RANGE[1])},{num(g(U_RANGE[1]))}) {{$G_{j}$}};')
    for (i, j), (u, v) in sorted(rec.items()):
        out.append(rf'  \fill ({num(u)},{num(v)}) circle (1.6pt);')
    out.append(r'\end{tikzpicture}')
    return '\n'.join(out) + '\n'


if __name__ == '__main__':
    F, G, rec = build()
    for (i, j), (u, v) in sorted(rec.items()):
        print(f'common point of F_{i} and G_{j}: ({u}, {v})')
    with open('crossings.tex', 'w') as fh:
        fh.write(tikz(F, G, rec))
    print('equations (9) hold exactly; wrote crossings.tex')
