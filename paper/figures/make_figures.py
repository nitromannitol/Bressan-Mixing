"""The figures of the paper.

naive, shared and formula are computed exactly, on grids of cells, and checked;
refine, moves-turn and moves-exchange are schematics (moves-exchange tracks and
checks its rectangles). exchange, scales, recursion and finest are no longer
used in the paper.  The colours and the outline helper come from
../../proofs/figures/construction.py.
Run from any directory: python3 make_figures.py
"""
import os
import sys
from fractions import Fraction as Fr

import numpy as np

import matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
from matplotlib.patches import PathPatch, Rectangle, FancyArrowPatch, Polygon
from matplotlib.path import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'proofs', 'figures'))
import construction as c  # noqa: E402

BLUE, PALE = c.BLUE, c.PALE
SHADE = '#F1F1F1'
META = {'Creator': None, 'Producer': None, 'CreationDate': None}
plt.rcParams.update({'font.family': 'serif', 'mathtext.fontset': 'cm',
                     'font.size': 10})


def blue_patch(ax, M, x0, y0=0, scale=1):
    verts, codes = [], []
    for loop in c.outline(M):
        p = [(x0 + scale * i, y0 + scale * j) for i, j in loop]
        verts += p + [p[0]]
        codes += [Path.MOVETO] + [Path.LINETO] * (len(p) - 1) + [Path.CLOSEPOLY]
    ax.add_patch(PathPatch(Path(verts, codes), facecolor=BLUE,
                           edgecolor='none', linewidth=0))




MIX = '#93A9C6'   # fine stripes, drawn as a single tone


def _rect(ax, x0, y0, w, h, color, **kw):
    ax.add_patch(Rectangle((x0, y0), w, h, facecolor=color, edgecolor='none',
                           linewidth=0, **kw))


def _arrow(ax, a, b, **kw):
    kw.setdefault('color', 'black')
    ax.add_patch(FancyArrowPatch(a, b, arrowstyle='-|>', mutation_scale=8,
                                 linewidth=0.8, **kw))


def _turn_arrow(ax, cx, cy, r, ccw, color='black'):
    """A circular arrow of radius r about (cx, cy), counterclockwise or not."""
    import numpy as np
    from matplotlib.patches import Arc
    a0, a1 = (-40, 220) if ccw else (-40, 220)
    ax.add_patch(Arc((cx, cy), 2 * r, 2 * r, theta1=a0, theta2=a1, color=color,
                     linewidth=0.8))
    th = np.radians(a1 if ccw else a0)
    tip = (cx + r * np.cos(th), cy + r * np.sin(th))
    d = (-np.sin(th), np.cos(th)) if ccw else (np.sin(th), -np.cos(th))
    ax.add_patch(FancyArrowPatch((tip[0] - 0.02 * d[0], tip[1] - 0.02 * d[1]),
                                 (tip[0] + 0.12 * d[0], tip[1] + 0.12 * d[1]),
                                 arrowstyle='-|>', mutation_scale=6, linewidth=0.8,
                                 color=color, shrinkA=0, shrinkB=0))


def refine():
    """Schematic, n = 4: a column of width 1 and height 4 with stripes of
    period 4; the right half (outlined) moves down by half a period, 2, as the
    arrow shows; then each square turns by a quarter turn in the direction of
    its arrow, which gives stripes of period 1."""
    ORANGE = '#E8892B'
    gap, H = 1.45, 4
    W = 3 + 2 * gap + 0.45
    fig = plt.figure(figsize=(2.9, 2.9 * (H + 0.25) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, W - 0.05)
    ax.set_ylim(-0.12, H + 0.13)
    ax.axis('off')
    for k in range(3):
        x0 = k * (1 + gap)
        _rect(ax, x0, 0, 1, H, PALE)
        if k == 0:
            _rect(ax, x0, 0, 1, 2, BLUE)
        elif k == 1:
            _rect(ax, x0, 0, 0.5, 2, BLUE)
            _rect(ax, x0 + 0.5, 2, 0.5, 2, BLUE)
        else:
            for j in range(H):
                _rect(ax, x0, j, 1, 0.5, BLUE)
        for j in range(1, H):
            ax.plot([x0, x0 + 1], [j, j], color='white', linewidth=0.9)
        if k == 0:
            ax.add_patch(Rectangle((x0 + 0.5, 0), 0.5, H, fill=False, edgecolor=ORANGE,
                                   linewidth=1.2, linestyle=(0, (3, 2))))
            ax.add_patch(FancyArrowPatch((x0 + 1.2, 3.2), (x0 + 1.2, 1.2), arrowstyle='-|>',
                                         mutation_scale=9, linewidth=1.3, color=ORANGE,
                                         shrinkA=0, shrinkB=0))
        if k == 1:
            for j in range(H):
                _turn_arrow(ax, x0 + 0.5, j + 0.5, 0.27, ccw=(j < 2), color=ORANGE)
        if k < 2:
            a = x0 + 1 + (0.45 if k == 0 else 0.2) * gap
            _arrow(ax, (a, H / 2), (x0 + 1 + 0.85 * gap, H / 2))
            ax.text((a + x0 + 1 + 0.85 * gap) / 2, H / 2 + 0.15, 'shift' if k == 0 else 'turn',
                    ha='center', va='bottom', fontsize=8)
    fig.savefig(os.path.join(HERE, 'refine.pdf'), metadata=META)
    plt.close(fig)






# ------------------------------------------------ two widths, computed exactly
def _construction(n, J, N):
    """The sequence S_J(T^2) of Section 2 on cells of side 1/N, eps = n^-J. For a
    column D = [a, a + w) with subcolumns D_1, ..., D_n of width l = w/n:
        S_0(D) = shift of [a + w/2, 1) x T down by n w / 2,
        S_{j+1}(D) = nu_n S_j(D_n) nu_{n-1} (xi_{n-1} S_j(D_{n-1}) xi_{n-1} rho_{n-2})
                     ... (xi_2 S_j(D_2) xi_2 rho_1) S_j(D_1),
    where nu_k shifts the right half of D_k down by w/2 and turns D_k, rho_k
    turns D_k, and xi_k exchanges around D_k. Here S(D) below is S_j(D). An exchange is five half turns of squares of side l in each row
    (the two outer squares, the middle square, the two outer squares again),
    which fixes D_k pointwise; a turn moves the occupied half of each square to
    the bottom, which we check. Returns the moves of S(n, J) in order, as
    (kind, f, cost, tag), with marks (f = None) between the stages."""
    eps = Fr(1, n ** J)
    out = []

    def cell(v):
        q = Fr(v) * N
        assert q.denominator == 1, 'the grid does not resolve ' + str(v)
        return int(q)

    def shift(a, b, d):
        def f(M):
            M = M.copy(); M[a:b, :] = np.roll(M[a:b, :], -d, axis=1); return M
        return f

    def half_turns(M, x0, L):         # a half turn of each square of side L in [x0, x0 + L)
        for y in range(0, N, L):
            M[x0:x0 + L, y:y + L] = M[x0:x0 + L, y:y + L][::-1, ::-1]

    def exchange(b, L):               # middle column [b, b + L); its neighbors' halves of width L/2
        def f(M):
            M = M.copy()
            r = b - L // 2
            for x in (r, b + L // 2):
                half_turns(M, x, L)
            half_turns(M, b, L)
            for x in (r, b + L // 2):
                half_turns(M, x, L)
            return M
        return f

    def turn(x0, L):                  # move the occupied half of each square to the bottom
        X, Y = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        def f(M):
            M = M.copy()
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert left or right, 'a square is not half occupied'
                new = np.zeros_like(sq)
                if left:
                    new[L - 1 - Y, X] = sq[X, Y]      # counterclockwise
                else:
                    new[Y, L - 1 - X] = sq[X, Y]      # clockwise
                M[x0:x0 + L, y0:y0 + L] = new
            return M
        return f

    def S(a, w, tag):
        if w == eps:
            out.append(('shift', shift(cell(a + w / 2), N, cell(n * w / 2)), n * w, tag))
            return
        l = w / n
        L = cell(l)
        for k in range(n, 0, -1):
            b = a + (k - 1) * l
            out.append(('mark', None, 0, tag + (k, 'start')))
            if k >= n - 1:
                out.append(('direct', shift(cell(b + l / 2), cell(b + l), cell(w / 2)), w, tag))
                out.append(('turn', turn(cell(b), L), l, tag))
            out.append(('mark', None, 0, tag + (k, 'exchange')))
            if 2 <= k <= n - 1:
                out.append(('exchange', exchange(cell(b), L), 10 * l, tag))
            out.append(('mark', None, 0, tag + (k, 'sequence')))
            S(b, l, tag + (k,))
            out.append(('mark', None, 0, tag + (k, 'after')))
            if 2 <= k <= n - 1:
                out.append(('exchange', exchange(cell(b), L), 10 * l, tag))
                out.append(('turn', turn(cell(b - l), L), l, tag))
            out.append(('mark', None, 0, tag + (k, 'end')))
    S(Fr(0), Fr(1), ())
    return out


def _until(mv, M, mark=None):
    """Apply the moves of mv to M up to the given mark (all of them if None)."""
    for m in mv:
        if m[1] is None:
            if m[3] == mark:
                break
            continue
        M = m[1](M)
    return M


def scales():
    """The columns D_{k-1} = [1/4, 1/2), D_k = [1/2, 3/4), D_{k+1} = [3/4, 1) for
    n = 4 and J = 2, computed exactly on cells of side 1/128, during the moves
    for D_k: before the first exchange, after it, after the sequence of D_k
    (the left half P of D_{k+1} then holds the right half of D_{k-1} moved down
    by 1/2, which we check), after the second exchange and the turn of
    D_{k-1}, and after the moves for D_{k-1}."""
    n, N = 4, 128
    mv = _construction(n, 2, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A, Ah = Y < N // 2, (Y % 8) < 4
    assert np.array_equal(_until(mv, A), Ah), 'the construction does not end at A_h'
    assert sum(m[2] for m in mv) <= n + 23 * 2, 'cost above n + 23J'
    shots = [(3, 'exchange'), (3, 'sequence'), (3, 'after'), (3, 'end'), (2, 'end')]
    a, b = 32, 128                              # the window, in cells: three columns
    R, P = (48, 64), (96, 112)
    gap = 52
    W = b - a
    fig = plt.figure(figsize=(6.5, 6.5 * (N + 34) / (5 * W + 4 * gap)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 5 * W + 4 * gap)
    ax.set_ylim(-20, N + 14)
    ax.axis('off')
    labels = ('$\\xi_k$', '$S_j(D_k)$', '$\\xi_k\\,\\rho_{k-1}$', '$\\xi_{k-1}\\cdots\\rho_{k-2}$')
    for k, mark in enumerate(shots):
        M = _until(mv, A, mark)
        if mark == (3, 'after'):
            assert np.array_equal(M[P[0]:P[1], :], (Y >= N // 2)[P[0]:P[1], :])
        ox = k * (W + gap)
        ax.add_patch(Rectangle((ox, 0), W, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M[a:b, :], ox)
        for (u, v) in (R, P):
            ax.add_patch(Rectangle((ox + u - a, 0), v - u, N, fill=False,
                                   edgecolor='#222222', linewidth=0.7))
        for x in (32, 64):
            ax.plot([ox + x] * 2, [-3, 0], color='#888888', linewidth=0.6)
        if k == 0:
            for (u, v), name in ((R, '$R$'), (P, '$P$')):
                ax.text(ox + (u + v) / 2 - a, N + 2, name, ha='center', va='bottom', fontsize=8)
            for j, name in enumerate(('$D_{k-1}$', '$D_k$', '$D_{k+1}$')):
                ax.text(ox + 16 + 32 * j, -5, name, ha='center', va='top', fontsize=8)
        if k < 4:
            _arrow(ax, (ox + W + 0.12 * gap, N / 2), (ox + W + 0.88 * gap, N / 2))
        if k < 4:
            ax.text(ox + W + gap / 2, N / 2 + 3, labels[k], ha='center', va='bottom',
                    fontsize=6.8, linespacing=1.1)
    fig.savefig(os.path.join(HERE, 'scales.pdf'), metadata=META)
    plt.close(fig)


def finest():
    """Schematic of the sequence of a column D of width eps (drawn wide): the
    strip between the midpoint of D and the right edge of the torus moves down
    by n eps / 2, and nothing to the left of the midpoint moves."""
    ORANGE = '#E8892B'
    fig = plt.figure(figsize=(2.6, 2.6 * 1.32 / 1.42))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.08, 1.34)
    ax.set_ylim(-0.17, 1.15)
    ax.axis('off')
    ax.add_patch(Rectangle((0, 0), 1, 1, facecolor='#F4F6F9', edgecolor='#555555', linewidth=0.8))
    a, w = 0.38, 0.14
    m = a + w / 2
    ax.add_patch(Rectangle((m, 0), 1 - m, 1, facecolor='#F3C79A', edgecolor='none', alpha=0.85))
    ax.add_patch(Rectangle((a, 0), w, 1, fill=False, edgecolor='black', linewidth=1.0))
    ax.plot([m, m], [0, 1], color='black', linewidth=0.6, linestyle=(0, (2, 2)))
    ax.text(a + w / 2, -0.03, '$D$', ha='center', va='top', fontsize=12)
    ax.add_patch(FancyArrowPatch((0.74, 0.78), (0.74, 0.38), arrowstyle='-|>', mutation_scale=10,
                                 linewidth=1.3, color=ORANGE, shrinkA=0, shrinkB=0))
    ax.text(0.79, 0.58, r'$n\varepsilon/2$', ha='left', va='center', fontsize=12)
    ax.text(1.03, 0.97, 'right\nedge', ha='left', va='top', fontsize=9, linespacing=0.95)
    ax.annotate('', xy=(a, 1.025), xytext=(a + w, 1.025),
                arrowprops=dict(arrowstyle='<->', linewidth=0.6, shrinkA=0, shrinkB=0))
    ax.text(a + w / 2, 1.04, r'$\varepsilon$', ha='center', va='bottom', fontsize=11)
    fig.savefig(os.path.join(HERE, 'finest.pdf'), metadata=META)
    plt.close(fig)


def exchange():
    """Schematic of an exchange in one row of height l, drawn with l = 2: the
    right half R of the left column, the two halves of the middle column, and
    the left half P of the right column, each of width l/2, with a dot at its
    upper left corner. Half turns of the two outer squares of side l, then of
    the middle square, then of the two outer squares again: R and P change
    places, each turned upside down, and the two halves of the middle column
    return to their places. We track the four rectangles and check this."""
    cols = {'R': MIX, 'a': '#E3E9F1', 'b': '#CFD8E4', 'P': '#F3C79A'}
    row = [('R', 0), ('a', 0), ('b', 0), ('P', 0)]      # (name, turned by a half turn?)

    def half(row, i):                 # half turn of the square formed by positions i, i + 1
        (p, s), (q, t) = row[i], row[i + 1]
        row = list(row)
        row[i], row[i + 1] = (q, 1 - t), (p, 1 - s)
        return row
    rows = [row]
    rows.append(half(half(rows[-1], 0), 2))
    rows.append(half(rows[-1], 1))
    rows.append(half(half(rows[-1], 0), 2))
    assert rows[-1] == [('P', 1), ('a', 0), ('b', 0), ('R', 1)]
    outlined = [(0, 2), (1,), (0, 2)]
    gap = 2.1
    W = 4 * 4 + 3 * gap
    fig = plt.figure(figsize=(5.8, 5.8 * 3.85 / (W + 0.9)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.9, W + 0.05)
    ax.set_ylim(-1.22, 2.63)
    ax.axis('off')
    for k, rw in enumerate(rows):
        x0 = k * (4 + gap)
        for i, (name, t) in enumerate(rw):
            ax.add_patch(Rectangle((x0 + i, 0), 1, 2, facecolor=cols[name], edgecolor='white',
                                   linewidth=1.2))
            dx, dy = (0.2, 1.8) if t == 0 else (0.8, 0.2)
            ax.plot([x0 + i + dx], [dy], marker='o', markersize=2.2, color='black')
        if k == 0:
            for i, lab in ((0, '$R$'), (3, '$P$')):
                ax.text(x0 + i + 0.5, 2.08, lab, ha='center', va='bottom', fontsize=9)
            ax.annotate('', xy=(-0.35, 0), xytext=(-0.35, 2),
                        arrowprops=dict(arrowstyle='<->', linewidth=0.6, shrinkA=0, shrinkB=0))
            ax.text(-0.45, 1, r'$\ell$', ha='right', va='center', fontsize=9)
            ax.annotate('', xy=(0, -0.16), xytext=(1, -0.16),
                        arrowprops=dict(arrowstyle='<->', linewidth=0.6, shrinkA=0, shrinkB=0))
            ax.text(0.5, -0.25, r'$\ell/2$', ha='center', va='top', fontsize=8.5)
            ax.plot([1.05, 1.05, 2.95, 2.95], [-0.5, -0.58, -0.58, -0.5], color='black', linewidth=0.6)
            ax.text(2, -0.63, 'middle column', ha='center', va='top', fontsize=8.5)
        if k < 3:
            for i in outlined[k]:
                ax.add_patch(Rectangle((x0 + i, 0), 2, 2, fill=False, edgecolor='black',
                                       linewidth=0.9))
            _arrow(ax, (x0 + 4 + 0.18 * gap, 1), (x0 + 4 + 0.82 * gap, 1))
            ax.text(x0 + 4 + gap / 2, 1.12, ('half turns', 'half turn', 'half turns')[k],
                    ha='center', va='bottom', fontsize=6.5)
    fig.savefig(os.path.join(HERE, 'exchange.pdf'), metadata=META)
    plt.close(fig)


def moves_turn():
    """The moves shift_k and turn_k of Section 2 on a subcolumn D_k (drawn with
    n = 4: width l = 1 and height w = 4, one period of A_w): shift_k moves the
    right half down by w/2; turn_k turns each square counterclockwise in the
    rows with y mod w < w/2 and clockwise in the others, which gives A_l.
    Drawn at its printed width, 3 inches."""
    ORANGE = '#E8892B'
    gap, H = 1.9, 4
    W = 3 + 2 * gap + 0.2
    fig = plt.figure(figsize=(3.3, 3.3 * (H + 0.75) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, W - 0.05)
    ax.set_ylim(-0.6, H + 0.15)
    ax.axis('off')
    for k in range(3):
        x0 = k * (1 + gap)
        _rect(ax, x0, 0, 1, H, PALE)
        if k == 0:
            _rect(ax, x0, 0, 1, 2, BLUE)
        elif k == 1:
            _rect(ax, x0, 0, 0.5, 2, BLUE)
            _rect(ax, x0 + 0.5, 2, 0.5, 2, BLUE)
        else:
            for j in range(H):
                _rect(ax, x0, j, 1, 0.5, BLUE)
        for j in range(1, H):
            ax.plot([x0, x0 + 1], [j, j], color='white', linewidth=0.9)
        if k == 0:
            ax.add_patch(Rectangle((x0 + 0.5, 0), 0.5, H, fill=False, edgecolor=ORANGE,
                                   linewidth=1.2, linestyle=(0, (3, 2))))
            ax.add_patch(FancyArrowPatch((x0 + 1.22, 3.2), (x0 + 1.22, 1.2), arrowstyle='-|>',
                                         mutation_scale=10, linewidth=1.4, color=ORANGE,
                                         shrinkA=0, shrinkB=0))
            ax.text(x0 + 1.32, 2.2, r'$w/2$', ha='left', va='center', fontsize=9, color=ORANGE)
            ax.text(x0 + 0.5, -0.12, '$D_k$', ha='center', va='top', fontsize=11)
        if k == 1:
            for j in range(H):
                _turn_arrow(ax, x0 + 0.5, j + 0.5, 0.27, ccw=(j < 2), color=ORANGE)
        if k < 2:
            a = x0 + 1 + (0.5 if k == 0 else 0.15) * gap
            b = x0 + 1 + (0.95 if k == 0 else 0.85) * gap
            _arrow(ax, (a, H / 2), (b, H / 2))
            ax.text((a + b) / 2, H / 2 + 0.15, r'$\mathsf{shift}_k$' if k == 0 else r'$\mathsf{turn}_k$',
                    ha='center', va='bottom', fontsize=11)
    fig.savefig(os.path.join(HERE, 'moves-turn.pdf'), metadata=META)
    plt.close(fig)


def moves_exchange():
    """The move swap_k of Section 2 in one row of height l, drawn with l = 2:
    the two halves of D_{k-1}, of D_k and of D_{k+1}, each of width l/2 with a
    dot at its upper left corner. Half turns of the squares of side l whose
    left edges lie at -l/2 and l/2 from the left edge of D_k, then at 0, then
    at -l/2 and l/2 again: R and P change places, each turned by a half turn,
    and D_k returns to its place. We track the six rectangles and check this.
    Drawn at its printed width, 6.5 inches, in two rows."""
    cols = {'L': SHADE, 'R': MIX, 'a': '#E3E9F1', 'b': '#CFD8E4', 'P': '#F3C79A', 'Q': SHADE}
    row = [(x, 0) for x in 'LRabPQ']

    def half(row, i):                 # half turn of the square formed by positions i, i + 1
        (p, s), (q, t) = row[i], row[i + 1]
        row = list(row)
        row[i], row[i + 1] = (q, 1 - t), (p, 1 - s)
        return row
    rows = [row]
    rows.append(half(half(rows[-1], 1), 3))
    rows.append(half(rows[-1], 2))
    rows.append(half(half(rows[-1], 1), 3))
    assert rows[-1] == [('L', 0), ('P', 1), ('a', 0), ('b', 0), ('R', 1), ('Q', 0)]
    outlined = [(1, 3), (2,), (1, 3)]
    labels = (r'$-\ell/2,\ \ell/2$', r'$0$', r'$-\ell/2,\ \ell/2$')
    lead, gap, vgap = 3.0, 3.0, 1.9
    W = lead + 12 + gap
    pos = [(lead, 2 + vgap), (lead + 6 + gap, 2 + vgap), (lead, 0), (lead + 6 + gap, 0)]
    Ht = 4 + vgap + 1.0
    fig = plt.figure(figsize=(6.5, 6.5 * (Ht + 0.9) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(-0.9, Ht)
    ax.axis('off')
    for k, rw in enumerate(rows):
        x0, y0 = pos[k]
        for i, (name, t) in enumerate(rw):
            ax.add_patch(Rectangle((x0 + i, y0), 1, 2, facecolor=cols[name], edgecolor='white',
                                   linewidth=1.2))
            if name not in 'LQ':
                dx, dy = (0.2, 1.8) if t == 0 else (0.8, 0.2)
                ax.plot([x0 + i + dx], [y0 + dy], marker='o', markersize=2.6, color='black')
            if name in 'RP':
                ax.text(x0 + i + 0.5, y0 + 1, '$%s$' % name, ha='center', va='center', fontsize=11)
        if k == 0:
            for i, lab in ((1, r'$-\ell/2$'), (2, '$0$'), (3, r'$\ell/2$')):
                ax.plot([x0 + i] * 2, [y0 + 2, y0 + 2.18], color='black', linewidth=0.7)
                ax.text(x0 + i, y0 + 2.22, lab, ha='center', va='bottom', fontsize=9)
            for i, lab in ((0, '$D_{k-1}$'), (2, '$D_k$'), (4, '$D_{k+1}$')):
                ax.plot([x0 + i + 0.05, x0 + i + 0.05, x0 + i + 1.95, x0 + i + 1.95],
                        [y0 - 0.12, y0 - 0.22, y0 - 0.22, y0 - 0.12], color='black', linewidth=0.7)
                ax.text(x0 + i + 1, y0 - 0.3, lab, ha='center', va='top', fontsize=10)
        if k < 3:
            for i in outlined[k]:
                ax.add_patch(Rectangle((x0 + i, y0), 2, 2, fill=False, edgecolor='black',
                                       linewidth=1.1))
    for k in range(3):
        (xa, ya), (xb, yb) = pos[k], pos[k + 1]
        if ya == yb:
            s_, e_ = (xa + 6 + 0.15 * gap, ya + 1), (xb - 0.15 * gap, yb + 1)
        else:
            s_, e_ = (0.15 * lead, yb + 1), (xb - 0.15 * lead, yb + 1)
        _arrow(ax, s_, e_)
        ax.text((s_[0] + e_[0]) / 2, s_[1] + 0.15, labels[k], ha='center', va='bottom', fontsize=10)
    fig.savefig(os.path.join(HERE, 'moves-exchange.pdf'), metadata=META)
    plt.close(fig)


def formula():
    """The sequence refine_1(T^2) of Section 2 for n = 4, computed exactly on cells of
    side 1/32: the state after each factor of the recursion, from A to A_{1/4},
    in three rows. Before each refine_0(D_k), the column from the midpoint of D_k to
    the right edge of the torus, which refine_0(D_k) moves down by 1/2, is outlined.
    Drawn at its printed width, 6.5 inches."""
    ORANGE = '#E8892B'
    n, N = 4, 32
    mv = _construction(n, 1, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A, Ah = Y < N // 2, (Y % 8) < 4
    assert np.array_equal(_until(mv, A), Ah), 'S_1 does not end at A_{1/4}'
    marks = [None, (4, 'exchange'), (4, 'after'), (3, 'exchange'), (3, 'sequence'), (3, 'after'),
             (3, 'end'), (2, 'sequence'), (2, 'after'), (2, 'end'), 'all']
    sh, tu, sw = (lambda k, w=w: r'$\mathsf{%s}_%d$' % (w, k) for w in ('shift', 'turn', 'swap'))
    rf = lambda k: r'$\mathsf{refine}_0(D_%d)$' % k
    arrows = [sh(4) + '\n' + tu(4), rf(4), sh(3) + '\n' + tu(3), sw(3), rf(3),
              sw(3) + '\n' + tu(2), sw(2), rf(2), sw(2) + '\n' + tu(1), rf(1)]
    outline_before = {1: 4, 4: 3, 7: 2, 9: 1}      # state index -> k of the next S_0(D_k)
    states = [A if m is None else _until(mv, A, None if m == 'all' else m) for m in marks]
    lead, g, vg = 0.85, 0.85, 0.5
    rows_y = [2 * (1 + vg), 1 + vg, 0]
    pos = [(lead + (i % 4) * (1 + g), rows_y[i // 4]) for i in range(11)]
    W = lead + 4 + 3 * g
    Ht = 3 + 2 * vg
    fig = plt.figure(figsize=(6.5, 6.5 * (Ht + 0.35) / (W + 0.05)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W + 0.05)
    ax.set_ylim(-0.12, Ht + 0.23)
    ax.axis('off')
    for i, M in enumerate(states):
        x0, y0 = pos[i]
        ax.add_patch(Rectangle((x0, y0), 1, 1, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, x0, y0, 1 / N)
        for t in (0.25, 0.5, 0.75):
            ax.plot([x0 + t] * 2, [y0 - 0.04, y0], color='#888888', linewidth=0.6)
        if i in outline_before:
            a = (outline_before[i] - 1) / 4 + 1 / 8
            ax.add_patch(Rectangle((x0 + a, y0), 1 - a, 1, fill=False, edgecolor=ORANGE,
                                   linewidth=1.3, linestyle=(0, (3, 2))))
        if i == 0:
            for j in range(4):
                ax.text(x0 + 0.125 + 0.25 * j, y0 - 0.05, '$D_%d$' % (j + 1), ha='center',
                        va='top', fontsize=8)
    for i, lab in enumerate(arrows):
        (xa, ya), (xb, yb) = pos[i], pos[i + 1]
        if ya == yb:
            s_, e_ = (xa + 1 + 0.1 * g, ya + 0.5), (xb - 0.1 * g, yb + 0.5)
        else:
            s_, e_ = (0.1 * lead, yb + 0.5), (xb - 0.1 * lead, yb + 0.5)
        _arrow(ax, s_, e_)
        ax.text((s_[0] + e_[0]) / 2, s_[1] + 0.05, lab, ha='center', va='bottom', fontsize=9,
                linespacing=1.05)
    fig.savefig(os.path.join(HERE, 'formula.pdf'), metadata=META)
    plt.close(fig)


def recursion():
    """The recursion for n = 4, computed exactly. Left: the construction with
    J = 2 when the sequence of its third column D_3 has made the moves for its
    own two right subcolumns, with the columns D_1, ..., D_4 labelled. Right:
    the construction with J = 1 after the moves for its two right columns. The
    outlined square [1/2, 3/4) x [0, 1/4) on the left, magnified four times, is
    the picture on the right, which we check."""
    n = 4
    pics = []
    for J, N, mark in ((2, 128, (3, 3, 'end')), (1, 32, (3, 'end'))):
        X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
        pics.append((N, _until(_construction(n, J, N), Y < N // 2, mark)))
    (N2, M2), (N1, M1) = pics
    assert np.array_equal(M2[64:96, 0:32], M1), 'the square is not the shrunken copy'
    gap = 0.34
    W = 2 + gap
    fig = plt.figure(figsize=(4.8, 4.8 * 1.24 / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.01, W + 0.01)
    ax.set_ylim(-0.12, 1.12)
    ax.set_aspect('equal')
    ax.axis('off')
    for k, (N, M) in enumerate(pics):
        ox = k * (1 + gap)
        ax.add_patch(Rectangle((ox, 0), 1, 1, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, ox, 0, 1 / N)
    ax.add_patch(Rectangle((0.5, 0), 0.25, 0.25, fill=False, edgecolor='black', linewidth=1.0))
    for y0, y1 in ((0.25, 1), (0, 0)):
        ax.plot([0.75, 1 + gap], [y0, y1], color='#777777', linewidth=0.6, linestyle=(0, (3, 2)))
    for j in range(4):
        ax.plot([0.25 * j] * 2, [-0.03, 0], color='#888888', linewidth=0.6)
        ax.text(0.125 + 0.25 * j, -0.035, '$D_%d$' % (j + 1), ha='center', va='top', fontsize=8)
    ax.text(0.5, 1.02, '$S(4,2)$', ha='center', va='bottom', fontsize=8)
    ax.text(1.5 + gap, 1.02, '$S(4,1)$', ha='center', va='bottom', fontsize=8)
    fig.savefig(os.path.join(HERE, 'recursion.pdf'), metadata=META)
    plt.close(fig)


def naive():
    """The simplest construction, n = 4, computed exactly on 64 x 64 cells:
    A; the right halves of the columns of width 1/4 shifted by half a period;
    the squares turned, which gives A_{1/4}; the same with width 1/16, which
    gives A_{1/16}."""
    import numpy as np
    N = 64
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    M = Y < N // 2
    shots = [M.copy()]

    def turn_all(M, L):
        Xl, Yl = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        M = M.copy()
        for x0 in range(0, N, L):
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert left or right
                new = np.zeros_like(sq)
                if left:
                    new[L - 1 - Yl, Xl] = sq[Xl, Yl]
                else:
                    new[Yl, L - 1 - Xl] = sq[Xl, Yl]
                M[x0:x0 + L, y0:y0 + L] = new
        return M
    for L in (16, 4):                       # column widths, in cells
        M = M.copy()
        for x0 in range(0, N, L):
            M[x0 + L // 2:x0 + L, :] = np.roll(M[x0 + L // 2:x0 + L, :], -2 * L, axis=1)
        shots.append(M.copy())
        M = turn_all(M, L)
        shots.append(M.copy())
    assert np.array_equal(M, (Y % 4) < 2)
    gap = 20
    W = 5 * N + 4 * gap
    fig = plt.figure(figsize=(6.5, 6.5 * (N + 2) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(-1, N + 1)
    ax.axis('off')
    for k, M in enumerate(shots):
        ox = k * (N + gap)
        ax.add_patch(Rectangle((ox, 0), N, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, ox)
        if k < 4:
            _arrow(ax, (ox + N + 0.15 * gap, N / 2), (ox + N + 0.85 * gap, N / 2))
            ax.text(ox + N + gap / 2, N / 2 + 3, 'shift' if k % 2 == 0 else 'turn',
                    ha='center', va='bottom', fontsize=7)
    fig.savefig(os.path.join(HERE, 'naive.pdf'), metadata=META)
    plt.close(fig)


def shared():
    """The construction of Section 2 for n = 4 and J = 2, computed exactly on
    cells of side 1/128: at the start, and after the blocks of C_4, C_3, C_2 and
    C_1. The orange line marks the left edge of the last block made."""
    import numpy as np
    N = 128
    mv = _construction(4, 2, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A = Y < N // 2
    shots = [(None, A)]
    for k in (4, 3, 2, 1):
        shots.append((Fr(k - 1, 4), _until(mv, A, (k, 'end'))))
    assert np.array_equal(shots[-1][1], (Y % 8) < 4)
    gap = 40
    W = 5 * N + 4 * gap
    fig = plt.figure(figsize=(6.5, 6.5 * (N + 4) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(-2, N + 2)
    ax.axis('off')
    for k, (p, M) in enumerate(shots):
        ox = k * (N + gap)
        ax.add_patch(Rectangle((ox, 0), N, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, ox)
        if p is not None and 0 < p < 1:
            ax.plot([ox + float(p) * N] * 2, [0, N], color='#E8892B', linewidth=1.6,
                    solid_capstyle='butt')
        if k < 4:
            _arrow(ax, (ox + N + 0.2 * gap, N / 2), (ox + N + 0.8 * gap, N / 2))
    fig.savefig(os.path.join(HERE, 'shared.pdf'), metadata=META)
    plt.close(fig)

if __name__ == '__main__':
    refine()
    naive()
    shared()
    exchange()
    moves_turn()
    moves_exchange()
    formula()
    scales()
    recursion()
    finest()
    print('wrote refine.pdf, naive.pdf, shared.pdf, exchange.pdf, scales.pdf, recursion.pdf, finest.pdf')
