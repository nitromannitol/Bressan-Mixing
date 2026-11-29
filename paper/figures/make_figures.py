"""The figures of the paper.

Figure 1 is computed exactly by ../../proofs/figures/construction.py
(B = 8, J = 2); the other figures are schematics.
Run from any directory: python3 make_figures.py
"""
import os
import sys
from fractions import Fraction as Fr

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


def flow(maps):
    """Three snapshots of the flow: A, the middle of the sweep, A_{1/64}."""
    times = [None, Fr(33, 64), Fr(0)]
    sets = [c.stage(maps, s) for s in times]
    N, gap = c.N, 40
    width = len(sets) * N + (len(sets) - 1) * gap
    fig = plt.figure(figsize=(6.5, 6.5 * N / width))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, N)
    ax.axis('off')
    for k, (s, M) in enumerate(zip(times, sets)):
        x0 = k * (N + gap)
        ax.add_patch(Rectangle((x0, 0), N, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, x0)
        if s is not None and 0 < s < 1:
            ax.plot([x0 + c.cells(s)] * 2, [0, N], color='black',
                    linewidth=1.1, solid_capstyle='butt')
    fig.savefig(os.path.join(HERE, 'flow.pdf'), metadata=META)
    plt.close(fig)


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
    period 4 (bottom half blue); after the shift of its right half by 2, with
    the direction of the quarter turn of each square; after the turns."""
    gap, H = 1.1, 4
    fig = plt.figure(figsize=(2.5, 2.5 * (H + 0.2) / (3 + 2 * gap)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, 3 + 2 * gap + 0.05)
    ax.set_ylim(-0.1, H + 0.1)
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
        if k == 1:
            for j in range(H):
                _turn_arrow(ax, x0 + 0.5, j + 0.5, 0.27, ccw=(j < 2), color='#E8892B')
        if k < 2:
            _arrow(ax, (x0 + 1 + 0.2 * gap, H / 2), (x0 + 1 + 0.8 * gap, H / 2))
            ax.text(x0 + 1 + gap / 2, H / 2 + 0.18, 'shift' if k == 0 else 'turn',
                    ha='center', va='bottom', fontsize=8)
    fig.savefig(os.path.join(HERE, 'refine.pdf'), metadata=META)
    plt.close(fig)

def sweep():
    """The moves near one column of width 1 (n = 4), with the position x_1
    horizontal and time vertical: the line moves from x_1 = 1 to x_1 = 0.
    The two swaps of the column are when the line is at 3/4 and 1/4, with
    R = [-1/2, 0) (outlined) and P = [1, 3/2) (solid); the columns of width
    1/4 have smaller boxes near the line."""
    LIGHT = '#8FB0D8'
    fig = plt.figure(figsize=(3.0, 2.0))
    ax = fig.add_axes([0.06, 0.06, 0.92, 0.9])
    ax.set_xlim(-1.15, 1.95)
    ax.set_ylim(-0.04, 1.12)
    ax.axis('off')
    ax.add_patch(Polygon([(1, 0), (1.9, 0), (1.9, 1), (0, 1)], closed=True,
                         facecolor=SHADE, edgecolor='none'))
    ax.plot([1, 0], [0, 1], color='#E8892B', linewidth=1.4)

    def boxes(e, l, color, lw):
        s1, s2 = 1 - (e + 3 * l / 4), 1 - (e + l / 4)    # times of the swaps
        ax.add_patch(Rectangle((e - l / 2, s1), l / 2, s2 - s1, facecolor='white',
                               edgecolor=color, linewidth=lw))
        ax.add_patch(Rectangle((e + l, s1), l / 2, s2 - s1, facecolor=color,
                               edgecolor=color, linewidth=lw))
    for e in (0.0, 0.25, 0.5, 0.75):
        boxes(e, 0.25, LIGHT, 0.6)
    boxes(0.0, 1.0, BLUE, 0.9)
    for sw in (0.25, 0.75):
        ax.add_patch(FancyArrowPatch((0.0, sw), (1.0, sw), arrowstyle='<|-|>',
                                     mutation_scale=6, linewidth=0.6, color='black',
                                     shrinkA=0, shrinkB=0))
    ax.add_patch(FancyArrowPatch((-1.1, 0), (1.93, 0), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.add_patch(FancyArrowPatch((-1.1, 0), (-1.1, 1.08), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.text(1.93, -0.05, '$x_1$', ha='right', va='top')
    ax.text(-0.25, 0.78, '$R$', ha='center', va='bottom')
    ax.text(1.25, 0.78, '$P$', ha='center', va='bottom')
    fig.savefig(os.path.join(HERE, 'sweep.pdf'), metadata=META)
    plt.close(fig)


def exchange_rows():
    """A swap by half turns of squares, l = 2: the square [0, 4)^2 with the
    strip R = [0, 1), the gap [1, 3) and the strip P = [3, 4); after the half
    turn of the square; after the half turns of the squares of side 1 in the
    strips and of side 2 in the gap.  Shades show the order of the small
    squares, and dots mark their lower left corners."""
    blues = ['#1F4A7C', '#3A6BA5', '#6E96C6', '#A9C2E0']
    oranges = ['#B5651D', '#D9823B', '#EBA86F', '#F5CFA9']
    greys = ['#BDBDBD', '#E3E3E3']
    pieces = []                            # (x, y, w, colour) at the start
    for j in range(4):
        pieces.append((0, j, 1, blues[j]))
        pieces.append((3, j, 1, oranges[j]))
    for j in range(2):
        pieces.append((1, 2 * j, 2, greys[j]))
    gap = 1.6
    fig = plt.figure(figsize=(4.4, 4.4 * 4.1 / (12 + 2 * gap)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, 12 + 2 * gap + 0.05)
    ax.set_ylim(-0.05, 4.05)
    ax.axis('off')

    def draw(ox, stage):
        for x, y, w, col in pieces:
            if stage == 0:
                X, Y, flipped = x, y, False
            else:                          # half turn of the big square
                X, Y = 4 - x - w, 4 - y - w
                flipped = stage == 1
            ax.add_patch(Rectangle((ox + X, Y), w, w, facecolor=col,
                                   edgecolor='white', linewidth=0.8))
            d = 0.13 * min(w, 1)
            cx, cy = (X + w - d, Y + w - d) if flipped else (X + d, Y + d)
            ax.plot([ox + cx], [cy], 'o', color='black', markersize=2.2)
    for k in range(3):
        draw(k * (4 + gap), k)
        if k < 2:
            x = k * (4 + gap) + 4
            _arrow(ax, (x + 0.15 * gap, 2), (x + 0.85 * gap, 2))
    fig.savefig(os.path.join(HERE, 'rows.pdf'), metadata=META)
    plt.close(fig)



# ---------------------------------------------------------------- the moves
def moves():
    """The two moves: a shift of a vertical strip by s, which offsets the
    stripes in the strip, and a quarter turn of a square."""
    fig = plt.figure(figsize=(4.2, 1.45))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, 4.25)
    ax.set_ylim(-0.32, 1.08)
    ax.axis('off')
    # Shift: stripes of period 1/2 in [0, 1.3) x [0, 1); the strip [0.5, 0.8)
    # moved up by s = 1/8.
    s0, a, b = 0.125, 0.5, 0.8
    _rect(ax, 0, 0, 1.3, 1, PALE)
    for y in (0, 0.5):
        _rect(ax, 0, y, a, 0.25, BLUE)
        _rect(ax, b, y, 1.3 - b, 0.25, BLUE)
    for y in (-0.5 + s0, s0, 0.5 + s0):
        lo, hi = max(0, y), min(1, y + 0.25)
        if hi > lo:
            _rect(ax, a, lo, b - a, hi - lo, BLUE)
    ax.add_patch(Rectangle((a, 0), b - a, 1, fill=False, edgecolor='#333333', linewidth=0.6))
    ax.add_patch(FancyArrowPatch((b + 0.12, 0.25), (b + 0.12, 0.25 + s0), arrowstyle='<|-|>',
                                 mutation_scale=5, linewidth=0.6, color='black', shrinkA=0, shrinkB=0))
    ax.text(b + 0.17, 0.25 + s0 / 2, '$s$', ha='left', va='center', fontsize=9)
    ax.text(0.65, -0.14, 'shift, cost $2s$', ha='center', va='center', fontsize=9)
    # Turn: a square with its left half blue, a quarter turn, its bottom half blue.
    x0, x1 = 1.95, 3.25
    _rect(ax, x0, 0, 1, 1, PALE)
    _rect(ax, x0, 0, 0.5, 1, BLUE)
    _rect(ax, x1, 0, 1, 1, PALE)
    _rect(ax, x1, 0, 1, 0.5, BLUE)
    _arrow(ax, (x0 + 1.06, 0.5), (x1 - 0.06, 0.5))
    _turn_arrow(ax, x0 + 0.5, 0.5, 0.27, ccw=True, color='#E8892B')
    ax.add_patch(FancyArrowPatch((x0, -0.03), (x0 + 1, -0.03), arrowstyle='<|-|>',
                                 mutation_scale=5, linewidth=0.6, color='black', shrinkA=0, shrinkB=0))
    ax.text(x0 + 0.5, -0.1, r'$\ell$', ha='center', va='top', fontsize=9)
    ax.text((x0 + x1 + 1) / 2, -0.22, r'turn, cost $\ell^2$', ha='center', va='center', fontsize=9)
    fig.savefig(os.path.join(HERE, 'moves.pdf'), metadata=META)
    plt.close(fig)


# ------------------------------------------------ two widths, computed exactly
def _construction(n, J, N):
    """The moves of Section 2 for the factor n and J widths, on cells of side
    1/N, as (position, order, function) in the order in which they are made:
    decreasing position, and at a given position in the order listed."""
    import numpy as np
    h = Fr(1, n ** J)
    cell = lambda v: int(Fr(v) * N) if (Fr(v) * N).denominator == 1 else None
    out = []

    def shift(a, b, d):
        def f(M):
            M = M.copy(); M[a:b, :] = np.roll(M[a:b, :], d, axis=1); return M
        return f

    def swap(r0, p0, w):
        def f(M):
            M = M.copy(); R = M[r0:r0 + w, :].copy()
            M[r0:r0 + w, :] = M[p0:p0 + w, :]; M[p0:p0 + w, :] = R; return M
        return f

    def turn(x0, L):
        X, Y = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
        def f(M):
            M = M.copy()
            for y0 in range(0, N, L):
                sq = M[x0:x0 + L, y0:y0 + L]
                left = sq[:L // 2].all() and not sq[L // 2:].any()
                right = sq[L // 2:].all() and not sq[:L // 2].any()
                assert left or right, 'a square is not covered on one half'
                new = np.zeros_like(sq)
                if left:
                    new[L - 1 - Y, X] = sq[X, Y]     # counterclockwise
                else:
                    new[Y, L - 1 - X] = sq[X, Y]     # clockwise
                assert new[:, :L // 2].all() and not new[:, L // 2:].any()
                M[x0:x0 + L, y0:y0 + L] = new
            return M
        return f

    k = 1
    while k * h / 8 < 1:
        t = k * h / 8
        out.append((t, 0, shift(cell(t), N, -cell(n * h / 4))))
        k += 2
    l = h
    while l < 1:
        L = cell(l)
        for i in range(1, int(1 / l) + 1):
            e = i * l
            r0, p0, w = cell(e - l / 2), cell(e + l), cell(l / 2)
            if e <= 1 - 2 * l:
                out.append((e + 3 * l / 4, 0, swap(r0, p0, w)))
                out.append((e + l / 4, 0, swap(r0, p0, w)))
            else:
                out.append((e + l / 4, 0, shift(r0, cell(e), -cell(n * l / 2))))
            out.append((e + l / 4, 1, turn(cell(e - l), L)))
        l *= n
    out.sort(key=lambda m: (-m[0], m[1]))
    return out


def scales():
    """The wide column [1/4, 1/2) for n = 4 and two widths, 1/16 and 1/4,
    computed exactly on cells of side 1/128, as the line passes."""
    import numpy as np
    n, N = 4, 128
    mv = _construction(n, 2, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    A, Ah = Y < N // 2, (Y % 8) < 4
    M = A
    for m in mv:
        M = m[2](M)
    assert np.array_equal(M, Ah), 'the construction does not end at A_h'
    # Snapshots: after the moves at positions greater than p (or at least p).
    shots = [(Fr(11, 16), False), (Fr(11, 16), True), (Fr(19, 32), False),
             (Fr(9, 16), True), (Fr(25, 128), False)]
    a, b = 24, 120                              # the window, in cells
    R, P = (48, 64), (96, 112)
    gap = 14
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
                M = m[2](M)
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
    fig.savefig(os.path.join(HERE, 'scales.pdf'), metadata=META)
    plt.close(fig)


if __name__ == '__main__':
    maps = c.construction()
    flow(maps)
    moves()
    refine()
    scales()
    sweep()
    exchange_rows()
    print('wrote flow.pdf, moves.pdf, refine.pdf, scales.pdf, sweep.pdf, rows.pdf')
