#!/usr/bin/env python3
"""The figures of "A counterexample to Bressan's mixing conjecture", computed
from the maps of Sections 2-4 and checked.

Figures 1-3 use B = 8 and J = 2.  Every map of Section 3 (the shears S_t, the
quarter turns Q_I, the exchanges E_I and the translations T_{R_I}(Delta))
then sends each cell of the grid of mesh 1/512 on the torus onto a cell: all
positions, labels and translations are multiples of 1/512, and the squares of
the quarter turns are unions of cells.  A union of cells is therefore
represented exactly by a boolean array, and the maps by permutations of the
cells.  Figure 4 uses p = 4 in Lemma 4.

Running this file first checks identity (1), Lemma 3, identity (2), Step 1 of
the proof of Lemma 3, every statement of the captions and the equal periods
of Lemma 4, and stops at the first failure.  Only then does it write, next to
itself, flow.pdf (Figure 1), refine.tex, exchange.tex and turn.tex (Figures
2-4, in TikZ), and the PNG copies flow.png, refine.png and exchange.png of
Figures 1-3 for the README of the repository.  It needs numpy, scipy and
matplotlib, and pdflatex and pdftoppm for the PNG files.
"""
from fractions import Fraction as Fr
import math
import os
import shutil
import subprocess
import sys
import tempfile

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


def strips(e, l):
    """R_I = [e - l/2, e) x T and P_I = [e + l, e + 3l/2) x T, as intervals."""
    return (e - l / 2, e), (e + l, e + 3 * l / 2)


def exchange(e, l):
    """E_I: exchanges R_I and P_I by horizontal translation."""
    (r0, r1), (p0, p1) = strips(e, l)
    r0, r1, p0, p1 = cells(r0), cells(r1), cells(p0), cells(p1)
    d = p0 - r0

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


def labels(e, l):
    """The labels t_1 and t_2 of the column [e - l, e) x T."""
    return e + l / 4, e + 3 * l / 4


def construction():
    """The maps f_1, ..., f_N of Section 3 as tuples (label, kind, map,
    column), in the order in which W applies them; column is (l, e)."""
    maps = []
    for k in range(int(1 / tau)):
        t = (k + HALF) * tau
        maps.append((t, 'S', translation(t, 1, B * tau), None))
    for l in WIDTHS:
        for e in columns(l):
            t1, t2 = labels(e, l)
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


def same_map(f, g):
    X, Y = grid()
    (Xf, Yf), (Xg, Yg) = f(X, Y), g(X, Y)
    return np.array_equal(Xf, Xg) and np.array_equal(Yf, Yg)


def commute(f, g):
    return same_map(lambda X, Y: f(*g(X, Y)), lambda X, Y: g(*f(X, Y)))


# ----------------------------------------------------------------------------
# Checks of the construction.

def check(condition, message):
    if not condition:
        sys.exit('FAILED: ' + message)
    print('ok   ' + message)


def check_construction(maps):
    X, Y = grid()
    shears = [m for m in maps if m[1] == 'S']
    check(len(shears) == int(1 / tau), 'there are 1/tau = %d shears' % len(shears))
    column_labels = [m[0] for m in maps if m[1] == 'Q'] + \
        [m[0] for m in maps if m[1] == 'E' and m[0] == labels(m[3][1], m[3][0])[1]]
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


def check_step1(maps):
    """Step 1 of the proof of Lemma 3: for every column I with an exchange,
    every map other than a shear whose label lies between t_1 and t_2 is
    supported in [e, e + l] x T and commutes with E_I."""
    X, Y = grid()
    ok, count = True, 0
    for l in WIDTHS:
        for e in columns(l):
            if e > 1 - 2 * l:
                continue
            t1, t2 = labels(e, l)
            for m in maps:
                if m[1] != 'S' and t1 < m[0] < t2:
                    Xm, Ym = m[2](X, Y)
                    moved = (Xm != X) | (Ym != Y)
                    xs = X[moved]
                    ok &= bool(xs.size == 0 or (xs.min() >= cells(e)
                                                and xs.max() < cells(e + l)))
                    ok &= commute(m[2], exchange(e, l))
                    count += 1
    check(ok and count > 0, 'Step 1 of Lemma 3: the %d maps other than shears '
          'with labels between t_1 and t_2 of a column I lie in [e, e+l] x T '
          'and commute with E_I' % count)


def check_exchanges(maps):
    """What Figure 3 shows, for every column with an exchange: E_I with label
    t_1, followed by the maps with labels in (t_1, t_2) and E_I with label
    t_2, translates R_I upward by Delta and fixes P_I, while the maps with
    labels in (t_1, t_2) alone fix R_I and translate P_I upward by Delta."""
    X, Y = grid()
    ok = True
    for l in WIDTHS:
        for e in columns(l):
            if e > 1 - 2 * l:
                continue
            t1, t2 = labels(e, l)
            D = B * l / 2
            (r0, r1), (p0, p1) = strips(e, l)
            R = (X >= cells(r0)) & (X < cells(r1))
            P = (X >= cells(p0)) & (X < cells(p1))
            first = [i for i, m in enumerate(maps)
                     if m[1] == 'E' and m[3] == (l, e) and m[0] == t1][0]
            between = [m for m in maps if t1 < m[0] < t2]
            last = [m for m in maps
                    if m[1] == 'E' and m[3] == (l, e) and m[0] == t2]
            Xw, Yw = apply([maps[first]] + between + last, X, Y)
            ok &= np.array_equal(Xw[R], X[R])
            ok &= np.array_equal(Yw[R], (Y[R] + cells(D)) % N)
            ok &= np.array_equal(Xw[P], X[P])
            ok &= np.array_equal(Yw[P], Y[P])
            Xo, Yo = apply(between, X, Y)
            ok &= np.array_equal(Xo[R], X[R]) and np.array_equal(Yo[R], Y[R])
            ok &= np.array_equal(Xo[P], X[P])
            ok &= np.array_equal(Yo[P], (Y[P] + cells(D)) % N)
    check(ok, 'in every column with an exchange, the maps with labels from '
              't_1 to t_2 translate R_I by Delta and fix P_I; without the '
              'exchange they fix R_I and translate P_I by Delta')


# ----------------------------------------------------------------------------
# Figure 1: the image of A_1 under the inverse of the composition of the maps
# with labels larger than t, for the following t.  None stands for a t larger
# than every label, where the image is A_1; at t = 0 it is A_h by (2).

FLOW_TIMES = [None, Fr(129, 128), Fr(15, 16), Fr(13, 16), Fr(5, 16), Fr(0)]


def stage(maps, s):
    """The set of z such that f_N o ... o f_{k+1}(z) lies in A_1, where
    f_{k+1}, ..., f_N are the maps with labels larger than s."""
    X, Y = grid()
    later = [m for m in maps if s is not None and m[0] > s]
    Xs, Ys = apply(later, X, Y)
    E = stripes(1, Xs, Ys)
    # The same set is the image of A_h under f_k o ... o f_1, by (2).
    Xp, Yp = apply([m for m in maps if s is None or m[0] <= s], X, Y)
    check(np.array_equal(image(stripes(h, X, Y), Xp, Yp), E),
          'Figure 1: the set at t = %s is also f_k o ... o f_1(A_h)'
          % ('above every label' if s is None else s))
    return E


def agrees(E, x0, x1, d, shift=0):
    """Whether E agrees on [x0, x1) x T with A_d translated upward by shift."""
    X, Y = grid()
    target = stripes(d, X, (Y - cells(shift)) % N)
    a, b = cells(x0), cells(x1)
    return np.array_equal(E[a:b], target[a:b])


def layout(E, pieces):
    """Whether E is, from x = 0 to x = 1, the pieces (x1, d, shift): A_d
    translated by shift on [x0, x1), where x0 is the end of the previous
    piece."""
    x0 = Fr(0)
    for x1, d, shift in pieces:
        if not agrees(E, x0, x1, d, shift):
            return False
        x0 = x1
    return x0 == 1


def check_flow(maps):
    """Figure 1 and the statements of its caption: each column of width 1/8
    is refined to A_{1/8} and then, to the right of the line, to A_{1/64}; in
    the fourth and fifth sets, the right half R_I of the next column to be
    refined lies in P_I, translated downward by 1/4 of the 1/2 that the
    shears give it before it returns."""
    sets = [stage(maps, s) for s in FLOW_TIMES]
    q = Fr(1, 4)
    expected = [
        [(1, 1, 0)],
        [(Fr(7, 8), 1, 0), (1, Fr(1, 8), 0)],
        [(Fr(7, 8), 1, 0), (Fr(59, 64), Fr(1, 8), 0), (1, h, 0)],
        [(Fr(11, 16), 1, 0), (Fr(3, 4), h, 0), (Fr(51, 64), Fr(1, 8), 0),
         (Fr(7, 8), h, 0), (Fr(15, 16), 1, -q), (1, h, 0)],
        [(Fr(3, 16), 1, 0), (Fr(1, 4), h, 0), (Fr(19, 64), Fr(1, 8), 0),
         (Fr(3, 8), h, 0), (Fr(7, 16), 1, -q), (1, h, 0)],
        [(1, h, 0)],
    ]
    for s, E, pieces in zip(FLOW_TIMES, sets, expected):
        check(layout(E, pieces), 'Figure 1: the set at t = %s is, from left '
              'to right, %s' % (s, ', '.join(
                  'A_%s%s up to x = %s' % (d, ' moved by %s' % sh if sh else '', x)
                  for x, d, sh in pieces)))
    # The strips held in the fourth and fifth sets are R_I of the columns
    # [5/8, 3/4) and [1/8, 1/4), which lie between t_1 and t_2.
    for s, e in [(FLOW_TIMES[3], Fr(3, 4)), (FLOW_TIMES[4], Fr(1, 4))]:
        t1, t2 = labels(e, Fr(1, 8))
        nxt = max(labels(c, Fr(1, 8))[0] for c in columns(Fr(1, 8))
                  if labels(c, Fr(1, 8))[0] < s)
        check(t1 < s < t2 and nxt == t1 and B * (t2 - s) == q
              and strips(e, Fr(1, 8))[1] == ((Fr(7, 8), Fr(15, 16)) if e == Fr(3, 4)
                                             else (Fr(3, 8), Fr(7, 16))),
              'Figure 1: at t = %s, the strip P_I of the next column to be '
              'refined, [%s, %s), holds R_I, translated by 1/4 of Delta = 1/2'
              % (s, e - Fr(1, 8), e))
    return sets


# ----------------------------------------------------------------------------
# Drawing helpers.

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


def num(v):
    v = ('%.4f' % float(v)).rstrip('0').rstrip('.')
    return '0' if v in ('', '-0') else v


def pt(x, y):
    return '(%s,%s)' % (num(x), num(y))


def tikz_set(M, x0, y0, unit):
    """TikZ commands filling the union of the cells of M in blue on a pale
    ground, a cell being a square of side `unit`, with the lower-left corner
    of M at (x0, y0)."""
    n0, n1 = M.shape
    out = [r'  \fill[pale] %s rectangle %s;' % (pt(x0, y0),
                                                 pt(x0 + n0 * unit, y0 + n1 * unit))]
    for loop in outline(M):
        out.append(r'  \fill[setblue] %s -- cycle;' % ' -- '.join(
            pt(x0 + i * unit, y0 + j * unit) for i, j in loop))
    return out


def colors():
    return [r'  \definecolor{setblue}{HTML}{%s}' % BLUE[1:],
            r'  \definecolor{pale}{HTML}{%s}' % PALE[1:]]


def write(name, text):
    path = os.path.join(HERE, name)
    with open(path, 'w') as f:
        f.write(text)
    print('wrote ' + path)


def draw_flow(sets):
    """Figure 1 as flow.pdf: the sets side by side at the full text width,
    6.5 inches, separated by thin white gaps, with the line {x = t} where
    0 < t < 1.  The boundaries of the blue sets are exact polygons."""
    import matplotlib
    matplotlib.use('pdf')
    import matplotlib.pyplot as plt
    from matplotlib.patches import PathPatch, Rectangle
    from matplotlib.path import Path
    gap = 24
    width = len(sets) * N + (len(sets) - 1) * gap
    fig = plt.figure(figsize=(6.5, 6.5 * N / width))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, N)
    ax.axis('off')
    for k, (s, M) in enumerate(zip(FLOW_TIMES, sets)):
        x0 = k * (N + gap)
        ax.add_patch(Rectangle((x0, 0), N, N, facecolor=PALE,
                               edgecolor='none', linewidth=0))
        verts, codes = [], []
        for loop in outline(M):
            p = [(x0 + i, j) for i, j in loop]
            verts += p + [p[0]]
            codes += [Path.MOVETO] + [Path.LINETO] * (len(p) - 1) + [Path.CLOSEPOLY]
        ax.add_patch(PathPatch(Path(verts, codes), facecolor=BLUE,
                               edgecolor='none', linewidth=0))
        if s is not None and 0 < s < 1:
            ax.plot([x0 + cells(s)] * 2, [0, N], color='black', linewidth=0.6,
                    solid_capstyle='butt')
    path = os.path.join(HERE, 'flow.pdf')
    fig.savefig(path, metadata={'Creator': None, 'Producer': None,
                                'CreationDate': None})
    plt.close(fig)
    print('wrote ' + path)


# ----------------------------------------------------------------------------
# Figure 2: identity (1) in one period of the column I = [0, 1/8) x T, where
# l = 1/8 and A_{Bl} = A_1, in the direction of the flow: A_{Bl}, its image
# under T_{R_I}(Delta)^{-1}, and the image of that under Q_I^{-1}, which is
# A_l.

def refine_sets():
    l = WIDTHS[-1]
    e, n = l, cells(l)
    X, Y = grid()
    left = stripes(B * l, X, Y)
    Tinv = translation(e - l / 2, e, -B * l / 2)
    middle = image(left, *Tinv(X, Y))
    right = image(middle, *quarter_turns(e, l, inverse=True)(X, Y))
    check(np.array_equal(right[:n], stripes(l, X, Y)[:n]),
          'Figure 2: the right panel is A_l')
    check(np.array_equal(image(right, *quarter_turns(e, l)(X, Y))[:n], middle[:n])
          and np.array_equal(image(right, *F(e, l)(X, Y))[:n], left[:n]),
          'Figure 2: Q_I carries the right panel onto the middle panel, '
          'and F_I carries it onto the left panel')
    # The middle panel: each square is half blue, the left half if the square
    # lies in A_{Bl} and the right half otherwise.
    ok = True
    for k in range(N // n):
        sq = middle[:n, k * n:(k + 1) * n]
        in_A = bool(stripes(B * l, np.array([0]), np.array([k * n]))[0])
        blue_half = sq[:n // 2] if in_A else sq[n // 2:]
        ok &= bool(blue_half.all() and sq.sum() == n * n // 2)
    check(ok, 'Figure 2: in the middle panel each square is blue on its left '
              'half if it lies in A_{Bl} and on its right half otherwise')
    # The direction of the turn of each square under Q_I^{-1}, read off the
    # map: a counterclockwise quarter turn sends the lower-left cell of the
    # square to its lower-right cell, a clockwise one to its upper-left cell.
    Xi, Yi = quarter_turns(e, l, inverse=True)(X, Y)
    turns = []
    for k in range(N // n):
        x, y = Xi[0, k * n], Yi[0, k * n]
        assert (x, y) in [(n - 1, k * n), (0, (k + 1) * n - 1)]
        turns.append('ccw' if (x, y) == (n - 1, k * n) else 'cw')
    check(turns == ['ccw'] * (B // 2) + ['cw'] * (B // 2),
          'Figure 2: Q_I^{-1} turns the squares in A_{Bl} counterclockwise '
          'and the others clockwise')
    return [left[:n], middle[:n], right[:n]], turns


def draw_refine(panels, turns):
    """Figure 2 as refine.tex, in units of the side l of the squares."""
    n = panels[0].shape[0]
    unit = 1 / n
    gap = 2.3                                   # between panels, in units of l
    xs = [k * (1 + gap) for k in range(3)]
    H = B                                       # one period, B squares
    out = [r'% Figure 2, written by construction.py: identity (1) in one period of a',
           r'% column I of width l, for B = 8, in units of l.  From left to right:',
           r'% A_{Bl}, its image under T_{R_I}(Delta)^{-1}, and the image of that',
           r'% under Q_I^{-1}, which is A_l.  The curved arrows give the direction',
           r'% in which Q_I^{-1} turns each square.',
           r'\begin{tikzpicture}[x=0.82cm,y=0.82cm,>={Stealth[length=4.5pt]}]']
    out += colors()
    for x0, M in zip(xs, panels):
        out += tikz_set(M, x0, 0, unit)
        for k in range(1, H):
            out.append(r'  \draw[white,line width=0.5pt] %s -- %s;'
                       % (pt(x0, k), pt(x0 + 1, k)))
    r = 0.27
    for k, d in enumerate(turns):
        c = (xs[1] + 0.5, k + 0.5)
        a, b = (-50, 230) if d == 'ccw' else (230, -50)
        start = (c[0] + r * math.cos(math.radians(a)), c[1] + r * math.sin(math.radians(a)))
        arc = r'%s arc[start angle=%d,end angle=%d,radius=%s]' % (pt(*start), a, b, num(r))
        out.append(r'  \draw[white,line width=1.6pt] %s;' % arc)
        out.append(r'  \draw[->,line width=0.6pt] %s;' % arc)
    y = H / 2
    out.append(r'  \draw[->] %s -- node[above] {$T_{R_I}(\Delta)^{-1}$} %s;'
               % (pt(xs[0] + 1.2, y), pt(xs[1] - 0.2, y)))
    out.append(r'  \draw[->] %s -- node[above] {$Q_I^{-1}$} %s;'
               % (pt(xs[1] + 1.2, y), pt(xs[2] - 0.2, y)))
    out.append(r'  \node[below] at %s {$A_{B\ell}$};' % pt(xs[0] + 0.5, 0))
    out.append(r'  \node[below] at %s {$A_\ell$};' % pt(xs[2] + 0.5, 0))
    out.append(r'  \draw %s -- %s -- %s -- %s;'
               % (pt(xs[0] + 0.5, H + 0.1), pt(xs[0] + 0.5, H + 0.22),
                  pt(xs[0] + 1, H + 0.22), pt(xs[0] + 1, H + 0.1)))
    out.append(r'  \node[above] at %s {$R_I$};' % pt(xs[0] + 0.75, H + 0.22))
    out.append(r'\end{tikzpicture}')
    write('refine.tex', '\n'.join(out) + '\n')


# ----------------------------------------------------------------------------
# Figure 3: a space-time diagram of the exchange E_I of the column
# I = [3/8, 1/2) x T of width l = 1/8, and of the exchange of the column
# [35/64, 9/16) x T of width l/B = 1/64, whose labels lie between those of I.
# Positions x and labels t are drawn in units of l, measured from e = 1/2.

EX_COARSE = (Fr(1, 8), Fr(1, 2))          # (l, e)
EX_FINE = (Fr(1, 64), Fr(9, 16))


def check_exchange_figure(maps):
    (l, e), (r, f) = EX_COARSE, EX_FINE
    t1, t2 = labels(e, l)
    s1, s2 = labels(f, r)
    (R, P), (Rf, Pf) = strips(e, l), strips(f, r)
    check(r == l / B and e <= 1 - 2 * l and f <= 1 - 2 * r
          and t1 < s1 < s2 < t2 and R[1] == e and P[0] == e + l
          and e < f - r and Pf[1] < e + l,
          'Figure 3: the finer column [%s, %s) has its labels between t_1 '
          'and t_2 and lies, with its strips, between R_I and P_I'
          % (f - r, f))
    check(commute(exchange(e, l), exchange(f, r))
          and commute(exchange(e, l), quarter_turns(f, r)),
          'Figure 3: its exchange and its quarter turns commute with E_I')
    shears = [m for m in maps if m[1] == 'S' and t1 < m[0] < t2]
    check(len(shears) * B * tau == B * l / 2 == B * (t2 - t1),
          'Figure 3: the %d shears with labels between t_1 and t_2 translate '
          'P_I by B(t_2 - t_1) = Delta' % len(shears))


def draw_exchange():
    """Figure 3 as exchange.tex."""
    (l, e), (r, f) = EX_COARSE, EX_FINE
    u = lambda v: (v - e) / l                   # position or label, in units
    t1, t2 = map(u, labels(e, l))
    s1, s2 = map(u, labels(f, r))
    (R0, R1), (P0, P1) = [tuple(map(u, s)) for s in strips(e, l)]
    (r0, r1), (p0, p1) = [tuple(map(u, s)) for s in strips(f, r)]
    lo, hi = Fr(0), Fr(1)                       # the labels from e to e + l
    x_lo, x_hi = Fr(-11, 10), Fr(17, 10)
    D = B * l / 2 / l                           # Delta, in units of l
    assert (R0, R1, P0, P1, t1, t2, D) == (-HALF, 0, 1, Fr(3, 2), Fr(1, 4), Fr(3, 4), 4)
    out = [r'% Figure 3, written by construction.py: the exchange E_I of the column',
           r'% I = [3/8, 1/2) x T, for B = 8, in units of l = 1/8 measured from',
           r'% e = 1/2, for the labels t from e to e + l (vertical scale 6/5 of the',
           r'% horizontal one).  Shaded: {x > t}, where',
           r'% the shears translate.  Blue: the content of R_I; gray: the content',
           r'% of P_I.  The small rectangles: the exchange of the column',
           r'% [35/64, 9/16) x T of width l/B, with labels 145/256 and 147/256.',
           r'\begin{tikzpicture}[x=4.7cm,y=5.6cm,>={Stealth[length=4.5pt]}]']
    out += colors()
    out.append(r'  \fill[black!11] %s -- %s -- %s -- %s -- cycle;'
               % (pt(lo, lo), pt(x_hi, lo), pt(x_hi, hi), pt(hi, hi)))
    rect = lambda a, b, c, d, col: r'  \fill[%s] %s rectangle %s;' % (col, pt(a, c), pt(b, d))
    gray = 'black!42'
    out += [rect(R0, R1, lo, t1, 'setblue'), rect(P0, P1, t1, t2, 'setblue'),
            rect(R0, R1, t2, hi, 'setblue'),
            rect(P0, P1, lo, t1, gray), rect(R0, R1, t1, t2, gray),
            rect(P0, P1, t2, hi, gray),
            rect(p0, p1, s1, s2, 'setblue'), rect(r0, r1, s1, s2, gray)]
    # The labels of the shears, each of which translates {x > t} by B tau.
    k0 = math.ceil((e + lo * l) / tau - HALF)
    k1 = math.floor((e + hi * l) / tau - HALF)
    for k in range(k0, k1 + 1):
        t = u((k + HALF) * tau)
        out.append(r'  \draw[white,line width=0.4pt] %s -- %s;' % (pt(t, t), pt(x_hi, t)))
    out.append(r'  \draw[thin] %s -- node[pos=0.93,above left=-1pt] {$x=t$} %s;'
               % (pt(lo, lo), pt(hi, hi)))
    for t in (t1, t2):
        out.append(r'  \draw[<->] %s -- node[above] {$E_I$} %s;' % (pt(R1, t), pt(P0, t)))
    for t in (s1, s2):
        out.append(r'  \draw[<->,>={Stealth[length=2.5pt]},line width=0.3pt] %s -- %s;'
                   % (pt(r1, t), pt(p0, t)))
    # Axes, ticks and the brackets of I, R_I and P_I.
    out.append(r'  \draw[->] %s -- %s node[above] {$t$};'
               % (pt(x_lo, lo), pt(x_lo, hi + Fr(3, 20))))
    for t, name in ((t1, 't_1'), (t2, 't_2')):
        out.append(r'  \draw %s -- %s node[left] {$%s$};'
                   % (pt(x_lo, t), pt(x_lo - Fr(1, 40), t), name))
    out.append(r'  \draw[->] %s -- %s node[right] {$x$};'
               % (pt(x_lo, lo), pt(x_hi + Fr(1, 10), lo)))
    def br(a, b, y, name, pos):
        d = Fr(1, 30) if pos == 'above' else -Fr(1, 30)
        return (r'  \draw %s -- %s -- %s -- %s;' % (pt(a, y), pt(a, y + d), pt(b, y + d), pt(b, y))
                + '\n' + r'  \node[%s] at %s {$%s$};' % (pos, pt((a + b) / 2, y + d), name))
    out.append(br(R0, R1, hi + Fr(1, 40), 'R_I', 'above'))
    out.append(br(P0, P1, hi + Fr(1, 40), 'P_I', 'above'))
    out.append(br(-1, 0, lo - Fr(1, 40), 'I', 'below'))
    out.append(r'\end{tikzpicture}')
    write('exchange.tex', '\n'.join(out) + '\n')


# ----------------------------------------------------------------------------
# Figure 4: the level curves of H(z) = |z|_{2p}^2 / 2 in (-1, 1)^2 for p = 4,
# and the set {H < alpha} u {H > beta} where the flow of w = chi(H) grad^perp H
# at a quarter of the period differs from the quarter turn.

P_TURN = 4
ALPHA, BETA = Fr(1, 50), Fr(81, 200)            # radii 1/5 and 9/10
TURN_RADII = [Fr(1, 5), Fr(3, 8), Fr(11, 20), Fr(29, 40), Fr(9, 10)]


def level_curve(c, n=400):
    """Points of the level curve {|z|_{2p} = c}, that is {H = c^2/2},
    counterclockwise, at polar angles 2 pi k / n."""
    th = 2 * np.pi * np.arange(n) / n
    rho = c / (np.cos(th) ** (2 * P_TURN) + np.sin(th) ** (2 * P_TURN)) ** (1 / (2 * P_TURN))
    return np.stack([rho * np.cos(th), rho * np.sin(th)], axis=1)


def check_turn():
    from scipy.integrate import solve_ivp
    p = P_TURN
    H = lambda z: 0.5 * (z[..., 0] ** (2 * p) + z[..., 1] ** (2 * p)) ** (1 / p)

    def field(_, z):
        r = (z[0] ** (2 * p) + z[1] ** (2 * p)) ** (1 / (2 * p))
        g1, g2 = z[0] ** (2 * p - 1) / r ** (2 * p - 2), z[1] ** (2 * p - 1) / r ** (2 * p - 2)
        return [-g2, g1]
    area = 4 * math.gamma(1 + 1 / (2 * p)) ** 2 / math.gamma(1 + 2 / (2 * p))
    check(all(r ** 2 / 2 in (ALPHA, BETA) for r in (TURN_RADII[0], TURN_RADII[-1]))
          and all(a < b for a, b in zip(TURN_RADII, TURN_RADII[1:])),
          'Figure 4: the extreme curves drawn are {H = alpha} and {H = beta}')
    worst_level = max(np.abs(H(level_curve(float(c))) - float(c) ** 2 / 2).max()
                      for c in TURN_RADII)
    check(worst_level < 1e-12, 'Figure 4: the curves drawn are level curves of H '
          '(error %.0e)' % worst_level)
    worst_period, worst_turn = 0, 0
    for c in TURN_RADII:
        z0 = level_curve(float(c), 8)[1]        # at the polar angle pi/4
        ret = lambda t, z: math.atan2(z[1], z[0]) - math.pi / 4
        ret.direction = 1
        sol = solve_ivp(field, (0, 3 * area), z0, rtol=1e-12, atol=1e-13,
                        events=ret, dense_output=True)
        T = [t for t in sol.t_events[0] if t > 1][0]
        worst_period = max(worst_period, abs(T - 2 * area))
        q = sol.sol(area / 2)                   # a quarter of the period 2|G|
        worst_turn = max(worst_turn, math.hypot(q[0] + z0[1], q[1] - z0[0]))
    check(worst_period < 1e-8, 'Figure 4: on each curve drawn, the flow of '
          'grad^perp H has period 2|G| = %.6f (error %.0e)' % (2 * area, worst_period))
    check(worst_turn < 1e-8, 'Figure 4: at a quarter of the period it is the '
          'counterclockwise quarter turn (error %.0e)' % worst_turn)


def draw_turn():
    """Figure 4 as turn.tex, in the coordinates of the square (-1, 1)^2."""
    poly = lambda Z: ' -- '.join(pt(*z) for z in Z) + ' -- cycle'
    out = [r'% Figure 4, written by construction.py: the level curves of',
           r'% H(z) = |z|_8^2/2 in the square (-1,1)^2, at the levels c^2/2 for',
           r'% c = 1/5, 3/8, 11/20, 29/40, 9/10, with the direction of the flow of',
           r'% grad^perp H.  Shaded: {H < alpha} and {H > beta}, alpha = 1/50,',
           r'% beta = 81/200, the levels of the extreme curves.',
           r'\begin{tikzpicture}[x=2.6cm,y=2.6cm,>={Stealth[length=4pt]}]']
    inner, outer = level_curve(float(TURN_RADII[0])), level_curve(float(TURN_RADII[-1]))
    out.append(r'  \fill[black!11,even odd rule] (-1,-1) rectangle (1,1) %s;' % poly(outer))
    out.append(r'  \fill[black!11] %s;' % poly(inner))
    out.append(r'  \draw[densely dotted] %s;' % poly(level_curve(1.0)))
    for c in TURN_RADII:
        out.append(r'  \draw[line width=0.5pt] %s;' % poly(level_curve(float(c))))
        if c == TURN_RADII[0]:
            continue
        Z = level_curve(float(c), 4000)
        for k in range(4):                      # at the polar angles k pi / 2
            i = k * 1000
            out.append(r'  \draw[->,line width=0.5pt] %s -- %s;'
                       % (pt(*Z[i - 6]), pt(*Z[i + 6])))
    out.append(r'  \draw[line width=0.5pt] (-1,-1) rectangle (1,1);')
    out.append(r'\end{tikzpicture}')
    write('turn.tex', '\n'.join(out) + '\n')


# ----------------------------------------------------------------------------
# PNG copies of Figures 1-3 for the README.

PREAMBLE = r"""\documentclass[11pt,border=3pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,nicefrac,tikz}
\usetikzlibrary{arrows.meta}
\begin{document}
\input{%s}
\end{document}
"""


def export_png():
    with tempfile.TemporaryDirectory() as tmp:
        for name in ('refine', 'exchange'):
            src = os.path.join(tmp, name + '-standalone.tex')
            with open(src, 'w') as f:
                f.write(PREAMBLE % os.path.join(HERE, name + '.tex'))
            subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                            '-output-directory', tmp, src], check=True,
                           stdout=subprocess.DEVNULL)
            subprocess.run(['pdftoppm', '-png', '-r', '220', '-singlefile',
                            os.path.join(tmp, name + '-standalone.pdf'),
                            os.path.join(tmp, name)], check=True)
            shutil.copy(os.path.join(tmp, name + '.png'), HERE)
        subprocess.run(['pdftoppm', '-png', '-r', '250', '-singlefile',
                        os.path.join(HERE, 'flow.pdf'), os.path.join(tmp, 'flow')],
                       check=True)
        shutil.copy(os.path.join(tmp, 'flow.png'), HERE)
    for name in ('flow', 'refine', 'exchange'):
        path = os.path.join(HERE, name + '.png')
        size = os.path.getsize(path)
        check(size < 300_000, 'wrote %s (%d kB)' % (path, size // 1000))


def main():
    maps = construction()
    check_construction(maps)
    check_step1(maps)
    check_exchanges(maps)
    sets = check_flow(maps)
    panels, turns = refine_sets()
    check_exchange_figure(maps)
    check_turn()
    draw_flow(sets)
    draw_refine(panels, turns)
    draw_exchange()
    draw_turn()
    export_png()


if __name__ == '__main__':
    main()
