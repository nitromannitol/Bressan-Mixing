#!/usr/bin/env python3
"""Figures 1-3 of "A counterexample to Bressan's mixing conjecture", computed
from the maps of Sections 2 and 3 with B = 8 and J = 2, and checked.

Every map of Section 3 (the shears S_t, the quarter turns Q_I, the exchanges
E_I and the translations T_{R_I}(Delta)) sends each cell of the grid of mesh
1/512 on the torus onto a cell: all positions, labels and translations are
multiples of 1/512, and the squares of the quarter turns are unions of cells.
A union of cells is therefore represented exactly by a boolean array, and the
maps by permutations of the cells.

Running this file checks identity (1), Lemma 3 and identity (2) at these
parameters, checks the statements of the captions, and writes stage.pdf
(Figure 1), refine.pdf (Figure 2) and exchange.tex (Figure 3) next to it.
It needs numpy and matplotlib.
"""
from fractions import Fraction as Fr
import os
import sys

import numpy as np

B, J = 8, 2
h = Fr(1, B**J)                                  # period of the final stripes
tau = h / 4                                      # mesh of the shear labels
WIDTHS = [B**(j - 1) * h for j in range(1, J + 1)]   # l_1 = h, ..., l_J = 1/B
N = 512                                          # cells per unit length
HALF = Fr(1, 2)
HERE = os.path.dirname(os.path.abspath(__file__))

BLUE = '#2F5F98'      # A_1 and its images
PALE = '#E6EBF1'      # their complements


def cells(v):
    """A multiple of 1/N, in cells."""
    v = Fr(v) * N
    assert v.denominator == 1, v
    return int(v)


def grid():
    """Lower-left corners (in cells) of all cells; X[i, j] = i, Y[i, j] = j."""
    return np.meshgrid(np.arange(N), np.arange(N), indexing='ij')


def stripes(d, X, Y):
    """Indicator of A_d = {0 <= y mod d < d/2} on the cells with corners X, Y."""
    D = cells(d)
    return (Y % D) < D // 2


# ----------------------------------------------------------------------------
# The maps.  Each acts on arrays of cell corners and returns their images.

def translation(x0, x1, s):
    """T_U(s) for the vertical strip U = [x0, x1) x T."""
    a, b, d = cells(x0), cells(x1), cells(s)

    def f(X, Y):
        m = (X >= a) & (X < b)
        Y = Y.copy()
        Y[m] = (Y[m] + d) % N
        return X, Y
    return f


def quarter_turns(e, l, inverse=False):
    """Q_I for the column I = [e - l, e) x T: each square of side l turns
    about its center, clockwise if it lies in A_{Bl} and counterclockwise
    otherwise.  With inverse=True, Q_I^{-1}."""
    x0, n, P = cells(e - l), cells(l), cells(B * l)

    def f(X, Y):
        m = (X >= x0) & (X < x0 + n)
        xl = X[m] - x0
        bottom = (Y[m] // n) * n
        yl = Y[m] - bottom
        clockwise = ((bottom % P) < P // 2) ^ inverse
        X, Y = X.copy(), Y.copy()
        # A clockwise quarter turn sends the cell with corner (xl, yl), in
        # coordinates of the square, to (yl, n-1-xl); a counterclockwise one
        # sends it to (n-1-yl, xl).
        X[m] = x0 + np.where(clockwise, yl, n - 1 - yl)
        Y[m] = bottom + np.where(clockwise, n - 1 - xl, xl)
        return X, Y
    return f


def exchange(e, l):
    """E_I: exchanges R_I = [e - l/2, e) x T and P_I = [e + l, e + 3l/2) x T
    by horizontal translation."""
    r0, r1 = cells(e - l / 2), cells(e)
    p0, p1 = cells(e + l), cells(e + 3 * l / 2)
    d = cells(3 * l / 2)

    def f(X, Y):
        mr = (X >= r0) & (X < r1)
        mp = (X >= p0) & (X < p1)
        X = X.copy()
        X[mr] += d
        X[mp] -= d
        return X, Y
    return f


def F(e, l):
    """F_I = T_{R_I}(Delta) o Q_I."""
    Q = quarter_turns(e, l)
    T = translation(e - l / 2, e, B * l / 2)
    return lambda X, Y: T(*Q(X, Y))


def columns(l):
    """Right edges e of the columns of width l."""
    return [i * l for i in range(1, int(1 / l) + 1)]


def construction():
    """The maps f_1, ..., f_N of Section 3 as tuples (label, kind, map,
    column), in the order in which W applies them; column is (l, e)."""
    maps = []
    for k in range(int(1 / tau)):
        t = (k + HALF) * tau
        maps.append((t, 'S', translation(t, 1, B * tau), None))
    for l in WIDTHS:
        for e in columns(l):
            t1, t2 = e + l / 4, e + 3 * l / 4
            maps.append((t1, 'Q', quarter_turns(e, l), (l, e)))
            if e <= 1 - 2 * l:
                maps.append((t1, 'E', exchange(e, l), (l, e)))
                maps.append((t2, 'E', exchange(e, l), (l, e)))
            else:
                maps.append((t1, 'T', translation(e - l / 2, e, B * l / 2),
                             (l, e)))
    # Increasing labels; the sort is stable, so maps of equal label keep the
    # order in which they were introduced (Q_I before E_I or T_{R_I}).
    maps.sort(key=lambda m: m[0])
    return maps


def apply(maps, X, Y):
    for m in maps:
        X, Y = m[2](X, Y)
    return X, Y


def image(S, X, Y):
    """The image of the set S of cells under the map z -> (X, Y)(z)."""
    out = np.zeros((N, N), bool)
    out[X[S], Y[S]] = True
    return out


# ----------------------------------------------------------------------------
# Checks.

def check(condition, message):
    if not condition:
        sys.exit('FAILED: ' + message)
    print('ok   ' + message)


def check_construction(maps):
    X, Y = grid()
    shears = [m for m in maps if m[1] == 'S']
    check(len(shears) == int(1 / tau), 'there are 1/tau = %d shears' % len(shears))
    column_labels = [m[0] for m in maps if m[1] == 'Q'] + \
        [m[0] for m in maps if m[1] == 'E' and m[0] == m[3][1] + 3 * m[3][0] / 4]
    check(len(set(column_labels)) == len(column_labels)
          and all(t % tau == 0 for t in column_labels)
          and not set(column_labels) & set(m[0] for m in shears),
          'the labels of the columns are distinct multiples of tau, '
          'different from the labels of the shears')

    def is_permutation(f):
        Xf, Yf = f(X, Y)
        return np.unique(Xf * N + Yf).size == N * N
    check(all(is_permutation(m[2]) for m in maps),
          'each of the %d maps is a permutation of the cells' % len(maps))

    # Identity (1) for every column of every width.
    ok = True
    for l in WIDTHS:
        for e in columns(l):
            XF, YF = F(e, l)(X, Y)
            inside = (X >= cells(e - l)) & (X < cells(e))
            ok &= np.array_equal(stripes(B * l, XF, YF)[inside],
                                 stripes(l, X, Y)[inside])
            ok &= np.array_equal(XF[~inside], X[~inside])
            ok &= np.array_equal(YF[~inside], Y[~inside])
    check(ok, 'identity (1) holds in every column of every width')

    # Lemma 3: W = F_{l_J} o ... o F_{l_1} o V with V(x, y) = (x, y + m(x) h).
    XW, YW = apply(maps, X, Y)
    XG, YG = X, Y
    for l in WIDTHS:
        for e in columns(l):
            XG, YG = F(e, l)(XG, YG)
    inverse = np.empty(N * N, dtype=np.int64)
    inverse[(XG * N + YG).ravel()] = np.arange(N * N)
    V = inverse[(XW * N + YW).ravel()].reshape(N, N)
    XV, YV = V // N, V % N
    shift = (YV - Y) % N
    check(np.array_equal(XV, X) and np.all(shift == shift[:, :1])
          and np.all(shift % cells(h) == 0),
          'Lemma 3: W = F_{l_J} o ... o F_{l_1} o V with V(x,y) = (x, y+m(x)h)')
    check(np.array_equal(stripes(1, XW, YW), stripes(h, X, Y)),
          'identity (2): W^{-1}(A_1) = A_h')


def check_exchanges(maps):
    """What Figure 3 shows, for every column with an exchange: E_I with label
    t_1, followed by the maps with labels in (t_1, e + l/2], carries R_I onto
    P_I translated upward by Delta/2; followed by the maps with labels in
    (t_1, t_2) and E_I with label t_2, it translates R_I upward by Delta."""
    X, Y = grid()
    ok = True
    for l in WIDTHS:
        for e in columns(l):
            if e > 1 - 2 * l:
                continue
            t1, t2, D = e + l / 4, e + 3 * l / 4, B * l / 2
            first = [i for i, m in enumerate(maps)
                     if m[1] == 'E' and m[3] == (l, e) and m[0] == t1][0]
            R = (X >= cells(e - l / 2)) & (X < cells(e))
            mid = [maps[first]] + [m for m in maps if t1 < m[0] <= e + l / 2]
            Xm, Ym = apply(mid, X, Y)
            ok &= np.array_equal(Xm[R], X[R] + cells(3 * l / 2))
            ok &= np.array_equal(Ym[R], (Y[R] + cells(D / 2)) % N)
            whole = [maps[first]] + [m for m in maps if t1 < m[0] <= t2]
            Xw, Yw = apply(whole, X, Y)
            ok &= np.array_equal(Xw[R], X[R])
            ok &= np.array_equal(Yw[R], (Y[R] + cells(D)) % N)
    check(ok, 'Figure 3: in every column with an exchange, R_I gains Delta/2 '
              'by the label e + l/2 and Delta by the label t_2')


def stage(maps, s):
    """The image of A_1 under the inverse of f_N o ... o f_{k+1}, where
    f_{k+1}, ..., f_N are the maps with labels larger than s: the set of z
    such that f_N o ... o f_{k+1}(z) lies in A_1."""
    X, Y = grid()
    Xs, Ys = apply([m for m in maps if m[0] > s], X, Y)
    E = stripes(1, Xs, Ys)
    # The same set is the image of A_h under f_k o ... o f_1, by (2).
    Xp, Yp = apply([m for m in maps if m[0] <= s], X, Y)
    check(np.array_equal(image(stripes(h, X, Y), Xp, Yp), E),
          'the stage at the label %s is also f_k o ... o f_1(A_h)' % s)
    return E


def strip_is(E, x0, x1, d, shift=0):
    """Whether E agrees on [x0, x1) x T with A_d translated upward by shift."""
    X, Y = grid()
    target = stripes(d, X, (Y - cells(shift)) % N)
    a, b = cells(x0), cells(x1)
    return np.array_equal(E[a:b], target[a:b])


# ----------------------------------------------------------------------------
# Drawing.

def outline(M):
    """Closed polygons, with the filled cells on their left, whose union is
    the union of the filled cells of the boolean array M (M[i, j] is the cell
    [i, i+1) x [j, j+1)).  They are filled with the nonzero rule."""
    n0, n1 = M.shape
    P = np.zeros((n0 + 2, n1 + 2), bool)
    P[1:-1, 1:-1] = M
    C = P[1:-1, 1:-1]
    out = {}

    def add(mask, a, b):
        for i, j in zip(*np.nonzero(mask)):
            out.setdefault((i + a[0], j + a[1]), []).append((i + b[0], j + b[1]))
    add(C & ~P[1:-1, :-2], (0, 0), (1, 0))   # bottom edges
    add(C & ~P[2:, 1:-1], (1, 0), (1, 1))    # right edges
    add(C & ~P[1:-1, 2:], (1, 1), (0, 1))    # top edges
    add(C & ~P[:-2, 1:-1], (0, 1), (0, 0))   # left edges
    loops = []
    while out:
        start = next(iter(out))
        loop, v = [start], start
        while True:
            w = out[v].pop()
            if not out[v]:
                del out[v]
            if w == start:
                break
            loop.append(w)
            v = w
        k = len(loop)          # drop the vertices where the direction is kept
        loops.append([loop[i] for i in range(k)
                      if (loop[i][0] - loop[i - 1][0], loop[i][1] - loop[i - 1][1])
                      != (loop[(i + 1) % k][0] - loop[i][0],
                          loop[(i + 1) % k][1] - loop[i][1])])
    return loops


def draw_set(ax, M, x0, y0, lines=()):
    """Draw the union of the filled cells of M on a pale ground, a cell being
    a unit square, with the lower-left corner of M at (x0, y0)."""
    from matplotlib.patches import PathPatch, Rectangle
    from matplotlib.path import Path
    n0, n1 = M.shape
    ax.add_patch(Rectangle((x0, y0), n0, n1, facecolor=PALE,
                           edgecolor='none', linewidth=0))
    verts, codes = [], []
    for loop in outline(M):
        pts = [(x0 + i, y0 + j) for i, j in loop]
        verts += pts + [pts[0]]
        codes += [Path.MOVETO] + [Path.LINETO] * (len(pts) - 1) + [Path.CLOSEPOLY]
    if verts:
        ax.add_patch(PathPatch(Path(verts, codes), facecolor=BLUE,
                               edgecolor='none', linewidth=0))
    for a, b in lines:
        ax.plot([x0 + a[0], x0 + b[0]], [y0 + a[1], y0 + b[1]],
                color='white', linewidth=0.6, solid_capstyle='butt')


def save_pdf(panels, gap, height_in, name, lines=()):
    """Write the boolean arrays `panels`, side by side with white gaps of
    `gap` cells, as a PDF of the given height, without any furniture."""
    import matplotlib
    matplotlib.use('pdf')
    import matplotlib.pyplot as plt
    width = sum(M.shape[0] for M in panels) + gap * (len(panels) - 1)
    height = panels[0].shape[1]
    fig = plt.figure(figsize=(height_in * width / height, height_in))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, height)
    ax.axis('off')
    x = 0
    for M in panels:
        draw_set(ax, M, x, 0, lines)
        x += M.shape[0] + gap
    path = os.path.join(HERE, name)
    fig.savefig(path, metadata={'Creator': None, 'Producer': None,
                                'CreationDate': None})
    plt.close(fig)
    print('wrote ' + path)


def figure_refine():
    """Figure 2: identity (1) in the column I = [0, l) x T of width l = 1/B,
    where A_{Bl} = A_1.  Left: A_{Bl}.  Middle: its image under
    T_{R_I}(Delta).  Right: the image of the middle set under Q_I^{-1}."""
    l = WIDTHS[-1]
    e, n = l, cells(l)
    X, Y = grid()
    left = stripes(B * l, X, Y)
    middle = image(left, *translation(e - l / 2, e, B * l / 2)(X, Y))
    right = image(middle, *quarter_turns(e, l, inverse=True)(X, Y))
    check(np.array_equal(right[:n], stripes(l, X, Y)[:n]),
          'Figure 2: the right panel is A_l')
    check(np.array_equal(image(right, *quarter_turns(e, l)(X, Y))[:n], middle[:n]),
          'Figure 2: Q_I carries the right panel onto the middle panel')
    check(np.array_equal(image(right, *F(e, l)(X, Y))[:n], left[:n]),
          'Figure 2: F_I carries the right panel onto the left panel')
    squares = [((0, k * n), (n, k * n)) for k in range(1, N // n)]
    save_pdf([left[:n], middle[:n], right[:n]], n // 8, 2.6, 'refine.pdf',
             lines=squares)


def figure_exchange():
    """Figure 3, as TikZ: the exchange E_I of a column I = [e - l, e) x T,
    drawn to scale in units of l with x measured from e, for B = 8, at the
    label t = e + l/2 midway between t_1 and t_2."""
    e, l = Fr(0), Fr(1)
    t1, t2, t = e + l / 4, e + 3 * l / 4, e + l / 2
    D = B * l / 2                                   # Delta
    R = (e - l / 2, e)                              # R_I
    P = (e + l, e + 3 * l / 2)                      # P_I
    top = D + l                                     # height of the drawing
    piece = (Fr(0), l)                              # followed part of R_I
    now = B * (t - t1)                              # its translation at t
    assert t1 < t < t2 and now == D / 2 and B * (t2 - t1) == D
    c = lambda v: ('%.4f' % float(v)).rstrip('0').rstrip('.')
    pt = lambda x, y: '(%s,%s)' % (c(x), c(y))
    cx = lambda U: (U[0] + U[1]) / 2
    cy = (piece[0] + piece[1]) / 2
    lines = [
        r'% Figure 3, written by construction.py: the exchange E_I of a column',
        r'% I = [e-l, e) x T, to scale in units of l, with x measured from e and',
        r'% B = 8.  R_I = [-1/2, 0), P_I = [1, 3/2), t_1 = 1/4, t_2 = 3/4, the',
        r'% line {x = t} at t = 1/2, Delta = 4.  The followed part of R_I',
        r'% (dashed, bottom) is carried by E_I with label t_1 to P_I, by the',
        r'% shears to height B(t - t_1) = 2 (blue) and B(t_2 - t_1) = Delta,',
        r'% and back to R_I by E_I with label t_2 (dashed, top).  The arrows',
        r'% join the centers of these positions.',
        r'\begin{tikzpicture}[x=0.9cm,y=0.9cm,>=stealth]',
        r'  \definecolor{setblue}{HTML}{%s}' % BLUE[1:],
        r'  \fill[black!9] %s rectangle %s;' % (pt(e - l, 0), pt(e, top)),
        r'  \fill[black!20] %s rectangle %s;' % (pt(R[0], 0), pt(R[1], top)),
        r'  \fill[black!20] %s rectangle %s;' % (pt(P[0], 0), pt(P[1], top)),
        r'  \draw[setblue,densely dashed,thick] %s rectangle %s;'
        % (pt(R[0], piece[0]), pt(R[1], piece[1])),
        r'  \fill[setblue] %s rectangle %s;'
        % (pt(P[0], piece[0] + now), pt(P[1], piece[1] + now)),
        r'  \draw[setblue,densely dashed,thick] %s rectangle %s;'
        % (pt(R[0], piece[0] + D), pt(R[1], piece[1] + D)),
        r'  \draw[->] %s -- %s -- %s -- %s;'
        % (pt(cx(R), cy), pt(cx(P), cy), pt(cx(P), cy + D), pt(cx(R), cy + D)),
        r'  \draw[thick] %s -- %s node[above] {$x=t$};'
        % (pt(t, Fr(-15, 100)), pt(t, top + Fr(55, 100))),
        r'  \draw %s -- %s node[below] {$t_1$};' % (pt(t1, 0), pt(t1, Fr(-12, 100))),
        r'  \draw %s -- %s node[below] {$t_2$};' % (pt(t2, 0), pt(t2, Fr(-12, 100))),
        r'  \node[below] at %s {$I$};' % pt(e - l / 2, Fr(-12, 100)),
        r'  \node[above] at %s {$R_I$};' % pt(cx(R), top),
        r'  \node[above] at %s {$P_I$};' % pt(cx(P), top),
        r'  \node[right] at %s {$\Delta$};' % pt(P[1], cy + D - Fr(3, 4)),
        r'\end{tikzpicture}',
    ]
    path = os.path.join(HERE, 'exchange.tex')
    with open(path, 'w') as f:
        f.write('\n'.join(lines) + '\n')
    print('wrote ' + path)


# Figure 1 shows the stage at which the maps with labels larger than S_STAGE
# have been inverted.  The column I = [3/8, 1/2) x T of width 1/8 has
# t_1 = 17/32 and t_2 = 19/32, so S_STAGE = 9/16 lies midway between them.
S_STAGE = Fr(9, 16)


def main():
    maps = construction()
    check_construction(maps)
    check_exchanges(maps)
    E = stage(maps, S_STAGE)
    # The statements of the caption of Figure 1.
    check(strip_is(E, 0, Fr(7, 16), 1), 'Figure 1: A_1 for x < 7/16')
    check(strip_is(E, Fr(1, 2), Fr(35, 64), Fr(1, 8)),
          'Figure 1: A_{1/8} for 1/2 <= x < 35/64')
    check(all(strip_is(E, a, b, h) for a, b in [(Fr(7, 16), Fr(1, 2)),
                                                (Fr(35, 64), Fr(5, 8)),
                                                (Fr(11, 16), 1)]),
          'Figure 1: A_{1/64} for the other x outside [5/8, 11/16)')
    check(strip_is(E, Fr(5, 8), Fr(11, 16), 1, shift=-Fr(1, 4)),
          'Figure 1: on [5/8, 11/16), the half-column R_I = [7/16, 1/2) x T '
          'of A_1, translated by (3/16, -1/4)')
    save_pdf([E], 0, 6.5, 'stage.pdf')
    figure_refine()
    figure_exchange()


if __name__ == '__main__':
    main()
