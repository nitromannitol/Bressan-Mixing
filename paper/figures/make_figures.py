"""The figures of the paper.

Figures 2-4 are computed exactly, on grids of cells, and checked; Figure 1
is a schematic.  The colours and the outline helper come from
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
    """The bottom-up recursion of Section 2 for the factor n and J levels, on
    cells of side 1/N: Psi_0 shifts the strip to the right of the line down by
    n/4 at t = 7/8, 5/8, 3/8, 1/8; Psi_J runs a copy of Psi_{J-1}, scaled by
    1/n, in each column of width 1/n from right to left, with the moves (i)-(iii)
    of the text made before the moves of the copy at the same position.  Swaps
    are made of real half turns, and every turn checks the height rule.
    Returns (t, depth, seq, kind, f, cost) in the order the moves are made."""
    out = []; seq = [0]
    cell = lambda v: (lambda q: int(q) if q.denominator == 1 else None)(Fr(v) * N)
    def add(t, depth, kind, f, cost):
        out.append((Fr(t), depth, seq[0], kind, f, Fr(cost))); seq[0] += 1
    def shift(a, b, d):                 # shift cells [a,b) down by d cells
        def f(M):
            M = M.copy(); M[a:b, :] = np.roll(M[a:b, :], -d, axis=1); return M
        return f
    def rot180(M, x0, x1, y0, y1):
        M[x0:x1, y0:y1] = M[x0:x1, y0:y1][::-1, ::-1]
    def swap(r0, w):                    # R=[r0,r0+w), gap [r0+w, r0+3w), P=[r0+3w, r0+4w); squares 2l=4w
        def f(M):
            M = M.copy(); S = 4 * w
            for y in range(0, N, S): rot180(M, r0, r0 + S, y, y + S)
            for y in range(0, N, w):
                rot180(M, r0, r0 + w, y, y + w); rot180(M, r0 + 3 * w, r0 + 4 * w, y, y + w)
            for y in range(0, N, 2 * w): rot180(M, r0 + w, r0 + 3 * w, y, y + 2 * w)
            return M
        return f
    def turn(x0, L, per):               # turn squares of side L in column [x0,x0+L); per = vertical period
        X, Y = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        def f(M):
            M = M.copy()
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert left or right, 'square not covered on one half'
                lower = (y0 % per) < per // 2
                assert left == lower, 'turn direction differs from the height rule'
                new = np.zeros_like(sq)
                if left: new[L - 1 - Y, X] = sq[X, Y]
                else: new[Y, L - 1 - X] = sq[X, Y]
                M[x0:x0 + L, y0:y0 + L] = new
            return M
        return f
    def psi(Jl, x0, w, depth):          # copy of Psi_Jl in [x0, x0+w), vertical period w
        if Jl == 0:
            for j in (7, 5, 3, 1):
                t = x0 + w * Fr(j, 8)
                add(t, depth, 'line', shift(cell(t), N, cell(n * w / 4)), 2 * n * w / 4)
            return
        l = w / n; L = cell(l)
        for k in range(n, 0, -1):
            a = x0 + (k - 1) * l
            if k >= n - 1:              # enter C_k: direct shift and turn
                add(a + l, depth, 'direct', shift(cell(a + l / 2), cell(a + l), cell(w / 2)), w)
                add(a + l, depth, 'turn', turn(cell(a), L, cell(w)), l * l * (1 / l))
            if 2 <= k <= n - 1:         # swaps of C_{k-1} while crossing C_k
                r0 = cell(a - l / 2)
                add(a + 3 * l / 4, depth, 'swap', swap(r0, cell(l / 2)), 8 * l * l / l)
                add(a + l / 4, depth, 'swap', swap(r0, cell(l / 2)), 8 * l * l / l)
                add(a + l / 4, depth, 'turn', turn(cell(a - l), L, cell(w)), l)
            psi(Jl - 1, a, l, depth + 1)
    psi(J, Fr(0), Fr(1), 0)
    out.sort(key=lambda m: (-m[0], m[1], m[2]))
    return out


def scales():
    """The wide column [1/4, 1/2) for n = 4 and two widths, 1/16 and 1/4,
    computed exactly on cells of side 1/128, as the line passes: before the
    column acts; after stage (1), the swap at 11/16; after stage (2), when the
    line reaches 9/16 and the swapped half has moved down by 1/2; after stage
    (3), the swap back and the turn at 9/16; after the line has passed."""
    import numpy as np
    n, N = 4, 128
    mv = _construction(n, 2, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A, Ah = Y < N // 2, (Y % 8) < 4
    M = A
    for m in mv:
        M = m[4](M)
    assert np.array_equal(M, Ah), 'the construction does not end at A_h'
    assert sum(m[5] for m in mv) <= 2 * n + 19 * 2, 'cost above 2n + 19J'
    # Snapshots: after the moves at positions greater than p (or at least p).
    shots = [(Fr(11, 16), False), (Fr(11, 16), True), (Fr(9, 16), False),
             (Fr(9, 16), True), (Fr(25, 128), False)]
    a, b = 24, 120                              # the window, in cells
    R, P = (48, 64), (96, 112)
    gap = 26
    W = b - a
    fig = plt.figure(figsize=(6.5, 6.5 * (N + 2) / (5 * W + 4 * gap)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 5 * W + 4 * gap)
    ax.set_ylim(-1, N + 1)
    ax.axis('off')
    for k, (p, incl) in enumerate(shots):
        M = A
        for m in mv:
            if m[0] > p or (incl and m[0] == p):
                M = m[4](M)
        if k == 2:   # after stage (2): P holds the right half, moved down by 1/2
            assert np.array_equal(M[P[0]:P[1], :], (Y >= N // 2)[P[0]:P[1], :])
        ox = k * (W + gap)
        ax.add_patch(Rectangle((ox, 0), W, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M[a:b, :], ox)
        for (u, v), name in ((R, 'R'), (P, 'P')):
            ax.add_patch(Rectangle((ox + u - a, 0), v - u, N, fill=False,
                                   edgecolor='#333333', linewidth=0.6))
        x = float(p * N) - a
        ax.plot([ox + x] * 2, [0, N], color='#E8892B', linewidth=1.6, solid_capstyle='butt')
        if k < 4:
            _arrow(ax, (ox + W + 0.15 * gap, N / 2), (ox + W + 0.85 * gap, N / 2))
        if k < 3:
            ax.text(ox + W + gap / 2, N / 2 + 3, ('swap', 'shifts', 'swap,\nturn')[k],
                    ha='center', va='bottom', fontsize=6.5, linespacing=0.95)
    fig.savefig(os.path.join(HERE, 'scales.pdf'), metadata=META)
    plt.close(fig)



def swap():
    """Schematic of a swap within one square of side 2l, drawn with l = 2: the
    strip of width l/2 on each side, cut into squares of side l/2 numbered 1-4
    and 5-8 from the bottom, and the gap between them, cut into two squares of
    side l marked a and b.  A half turn of the square sends the cell
    (x, y, w, h) to (4 - x - w, 4 - y - h), turned upside down; the half turns
    of the small squares then turn each cell upright again.  So the two strips
    are exchanged with the order of their squares reversed, and the two
    halves of the gap are exchanged."""
    S, gap = 4, 1.9
    CR, CP, CG = MIX, '#F3C79A', PALE
    start = [(0, j, 1, 1, str(j + 1), CR) for j in range(4)]
    start += [(1, 0, 2, 2, 'a', CG), (1, 2, 2, 2, 'b', CG)]
    start += [(3, j, 1, 1, str(j + 5), CP) for j in range(4)]
    turned = [(S - x - w, S - y - h, w, h, lab, col) for x, y, w, h, lab, col in start]
    final = {(x, y): lab for x, y, w, h, lab, col in turned}
    assert [final[(3, j)] for j in range(4)] == ['4', '3', '2', '1']
    assert [final[(0, j)] for j in range(4)] == ['8', '7', '6', '5']
    assert final[(1, 0)] == 'b' and final[(1, 2)] == 'a'
    W = 3 * S + 2 * gap
    fig = plt.figure(figsize=(4.2, 4.2 * (S + 0.2) / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, W + 0.05)
    ax.set_ylim(-0.1, S + 0.1)
    ax.axis('off')
    for k, (cells, rot) in enumerate(((start, 0), (turned, 180), (turned, 0))):
        x0 = k * (S + gap)
        for x, y, w, h, lab, col in cells:
            ax.add_patch(Rectangle((x0 + x, y), w, h, facecolor=col, edgecolor='white',
                                   linewidth=1.2))
            ax.text(x0 + x + w / 2, y + h / 2, lab, rotation=rot, ha='center',
                    va='center', fontsize=7)
        if k < 2:
            a, b = x0 + S + 0.2 * gap, x0 + S + 0.8 * gap
            _arrow(ax, (a, S / 2), (b, S / 2))
            ax.text((a + b) / 2, S / 2 + 0.15, ('half turn', 'half turns')[k],
                    ha='center', va='bottom', fontsize=6.5)
    fig.savefig(os.path.join(HERE, 'swap.pdf'), metadata=META)
    plt.close(fig)


def recursion():
    """The recursion for n = 4, computed exactly: the construction with J = 1
    when the line is halfway across the torus (position 1/2), and the
    construction with J = 2 when the line is halfway across the third column
    (position 5/8). The square [1/2, 3/4) x [0, 1/4) of the second picture,
    magnified four times, is the first picture, which we check."""
    n = 4
    pics = []
    for J, N, p in ((1, 32, Fr(1, 2)), (2, 128, Fr(5, 8))):
        X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
        M = Y < N // 2
        for m in _construction(n, J, N):
            if m[0] > p:
                M = m[4](M)
        pics.append((N, p, M))
    (N1, p1, M1), (N2, p2, M2) = pics
    assert np.array_equal(M2[64:96, 0:32], M1), 'the square is not the shrunken copy'
    gap = 0.18
    W = 2 + gap
    fig = plt.figure(figsize=(4.6, 4.6 / W))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.01, W + 0.01)
    ax.set_ylim(-0.01, 1.01)
    ax.set_aspect('equal')
    ax.axis('off')
    ORANGE = '#E8892B'
    for k, (N, p, M) in enumerate(pics):
        ox = k * (1 + gap)
        ax.add_patch(Rectangle((ox, 0), 1, 1, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, ox, 0, 1 / N)
        ax.plot([ox + float(p)] * 2, [0, 1], color=ORANGE, linewidth=1.4, solid_capstyle='butt')
    ox = 1 + gap
    ax.add_patch(Rectangle((ox + 0.5, 0), 0.25, 0.25, fill=False, edgecolor='black', linewidth=1.0))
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
    """The construction of Section 2 for n = 4 and two widths, 1/16 and 1/4,
    computed exactly on cells of side 1/128, at the line positions 1, 3/4,
    1/2, 1/4 and 0: the same steps as in naive(), carried out column by
    column as the line moves from right to left."""
    import numpy as np
    N = 128
    mv = _construction(4, 2, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A = Y < N // 2
    shots = []
    for p in (None, Fr(3, 4), Fr(1, 2), Fr(1, 4), Fr(0)):
        M = A
        if p is not None:
            for m in mv:
                if m[0] >= p:
                    M = m[4](M)
        shots.append((p, M))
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
    swap()
    scales()
    recursion()
    print('wrote refine.pdf, naive.pdf, shared.pdf, swap.pdf, scales.pdf, recursion.pdf')
