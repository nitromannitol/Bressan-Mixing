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
                if m[0] > p:
                    M = m[2](M)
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
    maps = c.construction()
    flow(maps)
    refine()
    naive()
    shared()
    scales()
    print('wrote flow.pdf, refine.pdf, naive.pdf, shared.pdf, scales.pdf')
