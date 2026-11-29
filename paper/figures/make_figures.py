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


def refine():
    """Schematic, n = 4: a column of width 1 and height 4 with A_4 (bottom half
    blue), after the shift of its right half by 2, after the turn: A_1."""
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
        if k < 2:
            _arrow(ax, (x0 + 1 + 0.2 * gap, H / 2), (x0 + 1 + 0.8 * gap, H / 2))
    fig.savefig(os.path.join(HERE, 'refine.pdf'), metadata=META)
    plt.close(fig)


def column():
    """Schematic of one column during the sweep, forward in time, n = 4: the
    column [-1, 0) of width 1 and height n = 4, R = [-1/2, 0), P = [1, 3/2).
    Fine stripes are drawn in one tone.  Panels: before the column acts; after
    the swap of R and P; the line has moved 1/2; after the swap back; after
    the turn.  Narrower columns are not drawn."""
    H, x0w, x1w = 4, -1.0, 2.0
    W, gap = x1w - x0w, 0.75
    fig = plt.figure(figsize=(6.5, 6.5 * (H + 0.55) / (5 * W + 4 * gap)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 5 * W + 4 * gap)
    ax.set_ylim(-0.05, H + 0.5)
    ax.axis('off')

    def coarse(ox, a, b, lo, hi):          # blue on [lo, hi) for x in [a, b)
        _rect(ax, ox + a - x0w, 0, b - a, H, PALE)
        _rect(ax, ox + a - x0w, lo, b - a, hi - lo, BLUE)

    for k in range(5):
        ox = k * (W + gap)
        _rect(ax, ox, 0, W, H, MIX)
        line = 0.75 if k < 2 else 0.25
        if k == 0:
            coarse(ox, -1, 0, 0, 2)
        elif k in (1, 2):
            coarse(ox, -1, -0.5, 0, 2)
            coarse(ox, 1, 1.5, 0, 2) if k == 1 else coarse(ox, 1, 1.5, 2, 4)
        elif k == 3:
            coarse(ox, -1, -0.5, 0, 2)
            coarse(ox, -0.5, 0, 2, 4)
        else:
            _rect(ax, ox, 0, 1, H, PALE)
            for j in range(H):
                _rect(ax, ox, j, 1, 0.5, BLUE)
        for a, b in ((-0.5, 0), (1, 1.5)):
            ax.add_patch(Rectangle((ox + a - x0w, 0), b - a, H, fill=False,
                                   edgecolor='#333333', linewidth=0.6))
        ax.text(ox + 0.75, H + 0.12, '$R$', ha='center', va='bottom')
        ax.text(ox + 2.25, H + 0.12, '$P$', ha='center', va='bottom')
        ax.plot([ox + line - x0w] * 2, [0, H], color='black', linewidth=1.3,
                solid_capstyle='butt')
        if k < 4:
            _arrow(ax, (ox + W + 0.15 * gap, H / 2), (ox + W + 0.85 * gap, H / 2))
    fig.savefig(os.path.join(HERE, 'column.pdf'), metadata=META)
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
    ax.plot([1, 0], [0, 1], color='black', linewidth=0.9)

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
    """How half turns exchange the two ends of a row: the row, after the half
    turn of the whole row, and after the half turns of its three pieces.
    A dot marks the lower-left corner of each piece to show its orientation."""
    pieces = [('R', 0.0, 0.5, BLUE), ('gap', 0.5, 1.5, SHADE), ('P', 1.5, 2.0, MIX)]
    fig = plt.figure(figsize=(5.6, 0.95))
    ax = fig.add_axes([0, 0, 1, 1])
    gapx = 0.9
    ax.set_xlim(-0.05, 3 * 2.0 + 2 * gapx + 0.05)
    ax.set_ylim(-0.08, 1.08)
    ax.axis('off')

    def draw(x0, layout):
        for (name, a, b, col), (pos_a, flipped) in zip(pieces, layout):
            w = b - a
            ax.add_patch(Rectangle((x0 + pos_a, 0), w, 1, facecolor=col,
                                   edgecolor='white', linewidth=0.8))
            cx = x0 + pos_a + (w - 0.12 if flipped else 0.12)
            cy = 0.88 if flipped else 0.12
            ax.plot([cx], [cy], 'o', color='black', markersize=2.6)
    # stage 1: as is; stage 2: whole row turned by pi; stage 3: pieces turned back
    draw(0, [(0.0, False), (0.5, False), (1.5, False)])
    draw(2.0 + gapx, [(1.5, True), (0.5, True), (0.0, True)])
    draw(2 * (2.0 + gapx), [(1.5, False), (0.5, False), (0.0, False)])
    for k in range(2):
        x = (k + 1) * 2.0 + k * gapx
        ax.add_patch(FancyArrowPatch((x + 0.15 * gapx, 0.5), (x + 0.85 * gapx, 0.5),
                                     arrowstyle='-|>', mutation_scale=8,
                                     linewidth=0.8, color='black'))
    fig.savefig(os.path.join(HERE, 'rows.pdf'), metadata=META)
    plt.close(fig)


if __name__ == '__main__':
    maps = c.construction()
    flow(maps)
    refine()
    column()
    sweep()
    exchange_rows()
    print('wrote flow.pdf, refine.pdf, column.pdf, sweep.pdf, rows.pdf')
