"""Figures 1-3 of the short paper.

Figures 1 and 2 are computed exactly by ../../proofs/figures/construction.py
(B = 8, J = 2); Figure 3 is a schematic in units of the column width.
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


def parking(maps):
    """Five exact snapshots of the construction run backward, from A_h toward
    A, around the column [1/8, 1/4) of width 1/8: before it acts, after its
    quarter turns, after the swap of R and P, when the line has moved half a
    column width, and after the swap back.  The line is drawn in black."""
    import numpy as np
    l, e = Fr(1, 8), Fr(1, 4)
    idx = [k for k, m in enumerate(maps) if m[3] == (l, e)]
    q, e1, e2 = idx                        # quarter turns, swap, swap back
    t1, t2 = maps[q][0], maps[e2][0]
    cuts = [(q, t1), (q + 1, t1), (e1 + 1, t1), (e2, t2), (e2 + 1, t2)]
    X0, Y0 = c.grid()
    S = c.stripes(c.h, X0, Y0)
    a, b = c.cells(e - l), c.cells(Fr(1, 2))
    N, gap = c.N, 36
    w = b - a
    width = 5 * w + 4 * gap
    fig = plt.figure(figsize=(6.5, 6.5 * (N + 40) / width))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, N + 40)
    ax.axis('off')
    for k, (upto, t) in enumerate(cuts):
        X, Y = X0, Y0
        for m in maps[:upto]:
            X, Y = m[2](X, Y)
        M = c.image(S, X, Y)[a:b, :]
        x0 = k * (w + gap)
        ax.add_patch(Rectangle((x0, 0), w, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, x0)
        ax.plot([x0 + c.cells(t) - a] * 2, [0, N], color='black',
                linewidth=1.0, solid_capstyle='butt')
        for name, (u0, u1) in zip('RP', c.strips(e, l)):
            ax.text(x0 + (c.cells(u0) + c.cells(u1)) / 2 - a, N + 12, '$%s$' % name,
                    ha='center', va='bottom', fontsize=9)
        if k < 4:
            ax.add_patch(FancyArrowPatch((x0 + w + 0.15 * gap, N / 2),
                                         (x0 + w + 0.85 * gap, N / 2),
                                         arrowstyle='-|>', mutation_scale=8,
                                         linewidth=0.8, color='black'))
    fig.savefig(os.path.join(HERE, 'parking.pdf'), metadata=META)
    plt.close(fig)


def refine():
    """One period of a column: A_{Bl}, after the translation, after the turns."""
    panels, _ = c.refine_sets()
    n, N = panels[0].shape[0], c.N           # column width and height in cells
    gap = 2.2 * n
    width = 3 * n + 2 * gap
    fig = plt.figure(figsize=(2.3, 2.3 * N / width))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(-4, N + 4)
    ax.axis('off')
    for k, M in enumerate(panels):
        x0 = k * (n + gap)
        ax.add_patch(Rectangle((x0, 0), n, N, facecolor=PALE, linewidth=0))
        blue_patch(ax, M, x0)
        for j in range(1, N // n):           # the squares of side l
            ax.plot([x0, x0 + n], [j * n] * 2, color='white', linewidth=0.5)
        if k < 2:
            ax.add_patch(FancyArrowPatch((x0 + n + 0.2 * gap, N / 2),
                                         (x0 + n + 0.8 * gap, N / 2),
                                         arrowstyle='-|>', mutation_scale=8,
                                         linewidth=0.8, color='black'))
    fig.savefig(os.path.join(HERE, 'refine.pdf'), metadata=META)
    plt.close(fig)


def exchange():
    """Space-time picture of one exchange, in units of the column width:
    the column is [-1, 0), R = [-1/2, 0), P = [1, 3/2), t_1 = 1/4, t_2 = 3/4."""
    t1, t2 = 0.25, 0.75
    fig = plt.figure(figsize=(4.6, 2.3))
    ax = fig.add_axes([0.08, 0.1, 0.9, 0.86])
    ax.set_xlim(-1.25, 1.95)
    ax.set_ylim(-0.02, 1.12)
    ax.axis('off')
    # Everything to the right of the line x_1 = t moves up.
    ax.add_patch(Polygon([(0, 0), (1.95, 0), (1.95, 1), (1, 1)], closed=True,
                         facecolor=SHADE, edgecolor='none'))
    ax.plot([0, 1], [0, 1], color='black', linewidth=0.8)

    def bar(x0, x1, y0, y1, color):
        ax.add_patch(Rectangle((x0, y0), x1 - x0, y1 - y0, facecolor=color,
                               edgecolor='none'))
    # R: its own content (blue) except while it waits in P.
    bar(-0.5, 0, 0, t1, BLUE)
    bar(-0.5, 0, t1, t2, PALE)
    bar(-0.5, 0, t2, 1, BLUE)
    # P: fine stripes, except while it holds the content of R.
    bar(1, 1.5, 0, t1, PALE)
    bar(1, 1.5, t1, t2, BLUE)
    bar(1, 1.5, t2, 1, PALE)
    ax.add_patch(FancyArrowPatch((1.25, t1 + 0.07), (1.25, t2 - 0.07),
                                 arrowstyle='-|>', mutation_scale=9,
                                 linewidth=1.0, color='white'))
    for t in (t1, t2):
        ax.add_patch(FancyArrowPatch((0.02, t), (0.98, t), arrowstyle='<|-|>',
                                     mutation_scale=7, linewidth=0.7,
                                     color='black'))
    # Axes and the few labels the text uses.
    ax.add_patch(FancyArrowPatch((-1.2, 0), (1.93, 0), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.add_patch(FancyArrowPatch((-1.2, 0), (-1.2, 1.1), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.text(1.93, -0.06, '$x_1$', ha='right', va='top')
    ax.text(-1.23, 1.1, '$t$', ha='right', va='top')
    ax.text(-0.25, 1.02, '$R$', ha='center', va='bottom')
    ax.text(1.25, 1.02, '$P$', ha='center', va='bottom')
    fig.savefig(os.path.join(HERE, 'exchange.pdf'), metadata=META)
    plt.close(fig)


def exchange_rows():
    """How half turns exchange the two ends of a row: the row, after the half
    turn of the whole row, and after the half turns of its three pieces.
    A dot marks the lower-left corner of each piece to show its orientation."""
    pieces = [('R', 0.0, 0.5, BLUE), ('gap', 0.5, 1.5, SHADE), ('P', 1.5, 2.0, PALE)]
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


def turn():
    """Level curves of H = (x_1^{2p} + x_2^{2p})^{1/p} / 2 in the square
    (-1,1)^2, for p = 4, with the region where the cut-off field rotates
    exactly shaded."""
    import numpy as np
    p, alpha, beta = 4, 0.04, 0.44
    fig = plt.figure(figsize=(2.0, 2.0))
    ax = fig.add_axes([0.02, 0.02, 0.96, 0.96])
    ax.set_xlim(-1.03, 1.03)
    ax.set_ylim(-1.03, 1.03)
    ax.set_aspect('equal')
    ax.axis('off')
    th = np.linspace(0, 2 * np.pi, 721)
    q = (np.cos(th) ** (2 * p) + np.sin(th) ** (2 * p)) ** (1 / p)

    def curve(level):
        r = np.sqrt(2 * level / q)
        return r * np.cos(th), r * np.sin(th)
    xo, yo = curve(beta)
    xi, yi = curve(alpha)
    ax.fill(np.concatenate([xo, xi[::-1]]), np.concatenate([yo, yi[::-1]]),
            color='#DCE6F2', linewidth=0)
    for level in np.linspace(0.06, 0.48, 8):
        x, y = curve(level)
        ax.plot(x, y, color=BLUE, linewidth=0.7)
    ax.add_patch(Rectangle((-1, -1), 2, 2, fill=False, edgecolor='black',
                           linewidth=0.8))
    fig.savefig(os.path.join(HERE, 'turn.pdf'), metadata=META)
    plt.close(fig)


def schedule():
    """The whole sweep in the plane of the position x_1 and the label t, for
    B = 4 and J = 2 (widths 1/16 and 1/4).  For each column with an exchange,
    the strips R (pale) and P (solid) are drawn between its two labels, while
    the right half of the column waits in P."""
    from fractions import Fraction as F
    Bs, widths = 4, [F(1, 16), F(1, 4)]
    colors = {F(1, 4): BLUE, F(1, 16): '#7C9FCB'}
    fig = plt.figure(figsize=(2.7, 2.7))
    ax = fig.add_axes([0.1, 0.1, 0.88, 0.88])
    ax.set_xlim(-0.03, 1.06)
    ax.set_ylim(-0.03, 1.06)
    ax.set_aspect('equal')
    ax.axis('off')
    ax.add_patch(Polygon([(0, 0), (1, 0), (1, 1)], closed=True,
                         facecolor=SHADE, edgecolor='none'))
    ax.plot([0, 1], [0, 1], color='black', linewidth=0.8)
    for l in widths:
        k = 1
        while k * l <= 1 - 2 * l:
            e = k * l
            t1, t2 = float(e + l / 4), float(e + 3 * l / 4)
            for (a, b), solid in (((e - l / 2, e), False), ((e + l, e + 3 * l / 2), True)):
                ax.add_patch(Rectangle((float(a), t1), float(b - a), t2 - t1,
                                       facecolor=colors[l] if solid else 'white',
                                       edgecolor=colors[l], linewidth=0.6))
            if l == widths[-1]:
                for t in (t1, t2):
                    ax.add_patch(FancyArrowPatch((float(e), t), (float(e + l), t),
                                                 arrowstyle='<|-|>', mutation_scale=5,
                                                 linewidth=0.5, color='black'))
            k += 1
    ax.add_patch(FancyArrowPatch((0, 0), (1.05, 0), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.add_patch(FancyArrowPatch((0, 0), (0, 1.05), arrowstyle='-|>',
                                 mutation_scale=7, linewidth=0.6, color='black'))
    ax.text(1.05, -0.03, '$x_1$', ha='right', va='top')
    ax.text(-0.03, 1.05, '$t$', ha='right', va='top')
    fig.savefig(os.path.join(HERE, 'schedule.pdf'), metadata=META)
    plt.close(fig)


if __name__ == '__main__':
    maps = c.construction()
    flow(maps)
    parking(maps)
    refine()
    exchange()
    exchange_rows()
    turn()
    schedule()
    print('wrote flow.pdf, parking.pdf, refine.pdf, exchange.pdf, rows.pdf, turn.pdf, schedule.pdf')
