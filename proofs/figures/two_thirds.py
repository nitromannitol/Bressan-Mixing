#!/usr/bin/env python3
"""The figures of the AI-generated paper "Mixing at cost (log 1/eps)^(2/3+o(1))"
(../two-thirds-upper-bound.tex), in the style of the figures of the paper
../../paper/bressan.pdf.

slide (Figure 1) is computed pointwise: the colour of each pixel of the image
is read off at the exact preimage of its centre under the slide, and checked
against Lemma 2.4.  step (Figure 2) is computed exactly on a grid of cells
and checked.  split (Figure 4) is computed exactly on a grid of cells and
checked against the table (3.6) of the paper.  distribution (Figure 3) is a
schematic.

Run from any directory: python3 two_thirds.py   (needs numpy and matplotlib)
"""
import os
import sys

import numpy as np
import matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
from matplotlib.patches import PathPatch, Rectangle, FancyArrowPatch
from matplotlib.path import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import construction as c  # noqa: E402  (colours and the outline helper)
META = {'Creator': None, 'Producer': None, 'CreationDate': None}
plt.rcParams.update({'font.family': 'serif', 'mathtext.fontset': 'cm',
                     'font.size': 10})

BLUE, PALE = c.BLUE, c.PALE            # the image of A and its complement
MIX = '#93A9C6'                        # finished columns: very fine rows, one tone
GREEN, ORANGE = '#2E9E5B', '#F28C28'   # the two halves of a prepared rectangle
GREY = '#8C95A3'                       # columns that no step uses


def arrow(ax, a, b, **kw):
    kw.setdefault('color', 'black')
    kw.setdefault('linewidth', 0.9)
    ax.add_patch(FancyArrowPatch(a, b, arrowstyle='-|>', mutation_scale=8,
                                 shrinkA=0, shrinkB=0, **kw))


def draw_cells(ax, M, x0, y0, cell, colors):
    """Draw the array M (indexed [i, j] = column i, row j) of colour keys: one
    background rectangle, then for each other key the union of its cells as
    polygons, so that the figure is exact at every magnification."""
    nx, ny = M.shape
    keys = sorted(set(np.unique(M)) - {0}, key=str)
    ax.add_patch(Rectangle((x0, y0), nx * cell, ny * cell, facecolor=colors[0],
                           edgecolor='none', linewidth=0))
    for k in keys:
        verts, codes = [], []
        for loop in c.outline(M == k):
            q = [(x0 + cell * i, y0 + cell * j) for i, j in loop]
            verts += q + [q[0]]
            codes += [Path.MOVETO] + [Path.LINETO] * (len(q) - 1) + [Path.CLOSEPOLY]
        ax.add_patch(PathPatch(Path(verts, codes), facecolor=colors[k],
                               edgecolor='none', linewidth=0))


# ------------------------------------------------------------------ Figure 1
def slide_preimage(x, y, W, h, a):
    """The preimage under the slide of [0, W] x [0, h] by a of the point (x, y):
    follow the flow of the field (-d_2 psi, d_1 psi) backwards for time a, where
    psi = min(y, h - y, h x / a, h (W - x) / a). Each point moves clockwise along
    the boundary of the rectangle {psi >= c}, c = psi(x, y), at speed 1 on its
    horizontal sides and h/a on its vertical sides."""
    c = min(y, h - y, h * x / a, h * (W - x) / a)
    xl, xr, yb, yt = a * c / h, W - a * c / h, c, h - c
    v = h / a
    t = a
    # the boundary, traversed counterclockwise (backwards in time)
    for _ in range(8):
        if t <= 1e-12:
            break
        if abs(y - yb) < 1e-12 and x < xr:          # bottom side, backwards: to the right
            s = min(t, xr - x); x += s; t -= s
        elif abs(x - xr) < 1e-12 and y < yt:        # right side, backwards: up
            s = min(t, (yt - y) / v); y += s * v; t -= s
        elif abs(y - yt) < 1e-12 and x > xl:        # top side, backwards: to the left
            s = min(t, x - xl); x -= s; t -= s
        elif abs(x - xl) < 1e-12 and y > yb:        # left side, backwards: down
            s = min(t, (y - yb) / v); y -= s * v; t -= s
        else:
            raise AssertionError((x, y))
    return x, y


def slide():
    """A slide of the rectangle [0, W] x [0, h] by a, drawn on a set that is
    constant on the two ends of width 3a/2 (Lemma 2.4)."""
    W, h, a = 6.0, 2.0, 0.5
    px = 40                                   # pixels per unit
    nx, ny = int(W * px), int(h * px)

    def X(x, y):                              # the set: stripes, constant on the ends
        if x < 1.5 * a:
            return 1
        if x > W - 1.5 * a:
            return 0
        return int(np.floor(2 * x)) % 2 if y < h / 2 else int(np.floor(2 * x + 1)) % 2

    def ext(x, y):                            # X, extended by its end values
        return 1 if x < 0 else 0 if x > W else X(x, y)

    before = np.zeros((nx, ny), dtype=int)
    after = np.zeros((nx, ny), dtype=int)
    for i in range(nx):
        for j in range(ny):
            x, y = (i + 0.5) / px, (j + 0.5) / px
            before[i, j] = X(x, y)
            p = slide_preimage(x, y, W, h, a)
            after[i, j] = X(*p)
            ideal = ext(x + a, y) if y < h / 2 else ext(x - a, y)
            assert after[i, j] == ideal, (x, y)          # Lemma 2.4
    gap = 1.9
    fig = plt.figure(figsize=(6.0, 6.0 * (h + 0.75) / (2 * W + gap + 0.1)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, 2 * W + gap + 0.05)
    ax.set_ylim(-0.4, h + 0.35)
    ax.set_aspect('equal')
    ax.axis('off')
    colors = {1: BLUE, 0: PALE}
    for k, M in enumerate((before, after)):
        x0 = k * (W + gap)
        draw_cells(ax, M, x0, 0, 1 / px, colors)
        ax.add_patch(Rectangle((x0, 0), W, h, fill=False, edgecolor='black', linewidth=0.8))
    for cc in (0.3, 0.65):                     # rectangles on which psi is constant
        xl, xr = a * cc / h, W - a * cc / h
        ax.add_patch(Rectangle((xl, cc), xr - xl, h - 2 * cc, fill=False,
                               edgecolor='black', linewidth=0.5, linestyle=(0, (3, 2))))
    arrow(ax, (W / 2 + 0.6, -0.2), (W / 2 - 0.6, -0.2))     # the lower half moves left
    arrow(ax, (W / 2 - 0.6, h + 0.2), (W / 2 + 0.6, h + 0.2))  # the upper half moves right
    a0, a1 = W + 0.15 * gap, W + 0.85 * gap
    arrow(ax, (a0, h / 2), (a1, h / 2))
    ax.text((a0 + a1) / 2, h / 2 + 0.12, r'$\mathsf{slide}_a(R)$', ha='center', va='bottom',
            fontsize=10)
    fig.savefig(os.path.join(HERE, 'two-thirds-slide.pdf'), metadata=META)
    plt.close(fig)


# ------------------------------------------------------------------ Figure 2
def pattern(N, H, rho, X, Y):
    """The rows of period H with the phase reversed on alternate columns of
    width rho, in cells: A_H xor g_rho, with g_rho(x) = floor(x / rho + 1/2) mod 2."""
    inA = (Y % H) < H // 2
    g = ((2 * X + rho) // (2 * rho)) % 2
    return inA ^ (g == 1)


def step():
    """One step on the whole torus, on cells of side 1/64: rows of period
    H = 1/2 with the phase reversed on alternate columns of width rho = 1/8;
    shifts of [j rho, 1) down by H/2 for j = 1, ..., 7; slides of the rows of
    height H/2 by rho/4, which on the whole torus are translations of the two
    halves of each row. The result is checked to be the pattern for H/2, rho/2."""
    N, H, rho = 64, 32, 8
    a = rho // 4
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    S0 = pattern(N, H, rho, X, Y)
    S1 = S0.copy()
    for j in range(1, N // rho):                 # shift [j rho, 1) down by H/2
        S1[j * rho:, :] = np.roll(S1[j * rho:, :], -H // 2, axis=1)
    assert np.array_equal(S1, ((Y % H) < H // 2) ^ (((2 * X) // rho) % 2 == 1))
    S2 = S1.copy()
    for y in range(N):
        left = (y % H) < H // 4 or (y % H) >= 3 * H // 4      # where A_H = A_{H/2}
        S2[:, y] = np.roll(S1[:, y], -a if left else a)
    assert np.array_equal(S2, pattern(N, H // 2, rho // 2, X, Y)), 'one step fails'

    gap = 22
    fig = plt.figure(figsize=(6.0, 6.0 * (N + 6) / (3 * N + 2 * gap + 2)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-1, 3 * N + 2 * gap + 1)
    ax.set_ylim(-1, N + 5)
    ax.set_aspect('equal')
    ax.axis('off')
    colors = {True: BLUE, False: PALE}
    for k, M in enumerate((S0, S1, S2)):
        x0 = k * (N + gap)
        draw_cells(ax, M, x0, 0, 1, colors)
        ax.add_patch(Rectangle((x0, 0), N, N, fill=False, edgecolor='#555555', linewidth=0.6))
        if k == 0:
            for j in range(1, N // rho):
                ax.plot([x0 + j * rho] * 2, [0, N], color=ORANGE, linewidth=0.9,
                        linestyle=(0, (2, 1.5)))
        if k < 2:
            a0, a1 = x0 + N + 0.2 * gap, x0 + N + 0.8 * gap
            arrow(ax, (a0, N / 2), (a1, N / 2))
            ax.text((a0 + a1) / 2, N / 2 + 1.5, 'shifts' if k == 0 else 'slides',
                    ha='center', va='bottom', fontsize=8)
    fig.savefig(os.path.join(HERE, 'two-thirds-step.pdf'), metadata=META)
    plt.close(fig)


# ------------------------------------------------------------------ Figure 3
def distribution():
    """Schematic of one round of the distribution in the proof of Lemma 3.1,
    over one vertical period d: the prepared rectangle (two halves, green and
    orange) beside the middle and side columns (grey band); its outer half is
    exchanged across the band, the right side moves down by d/2, and the half
    comes back."""
    Wd, Hd = 3.5, 3.0
    band = (1.55, 1.95)
    gap = 2.4
    fig = plt.figure(figsize=(6.0, 6.0 * (Hd + 0.2) / (4 * Wd + 3 * gap + 0.1)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.05, 4 * Wd + 3 * gap + 0.05)
    ax.set_ylim(-0.1, Hd + 0.1)
    ax.set_aspect('equal')
    ax.axis('off')
    labels = ['exchange', r'$\mathsf{finish}$', 'exchange']
    for k in range(4):
        x0 = k * (Wd + gap)
        ax.add_patch(Rectangle((x0, 0), Wd, Hd, facecolor='#F4F6F9', edgecolor='none'))
        ax.add_patch(Rectangle((x0 + band[0], 0), band[1] - band[0], Hd, facecolor=GREY,
                               edgecolor='none', alpha=0.55))
        for y in (Hd / 2,):
            ax.plot([x0, x0 + Wd], [y, y], color='#888888', linewidth=0.5,
                    linestyle=(0, (3, 2)))
        ax.add_patch(Rectangle((x0 + 0.95, 0), 0.6, 0.72, facecolor=GREEN, edgecolor='none'))
        if k == 0:
            ax.add_patch(Rectangle((x0 + 0.35, 0), 0.6, 0.72, facecolor=ORANGE, edgecolor='none'))
        elif k == 1:
            ax.add_patch(Rectangle((x0 + 1.95, 0), 0.6, 0.72, facecolor=ORANGE, edgecolor='none'))
        elif k == 2:
            ax.add_patch(Rectangle((x0 + 1.95, Hd / 2), 0.6, 0.72, facecolor=ORANGE,
                                   edgecolor='none'))
            arrow(ax, (x0 + 2.25, Hd - 0.08), (x0 + 2.25, Hd / 2 + 0.84))
        else:
            ax.add_patch(Rectangle((x0 + 0.95, Hd / 2), 0.6, 0.72, facecolor=ORANGE,
                                   edgecolor='none'))
        ax.add_patch(Rectangle((x0, 0), Wd, Hd, fill=False, edgecolor='#555555', linewidth=0.6))
        if k < 3:
            a0, a1 = x0 + Wd + 0.15 * gap, x0 + Wd + 0.85 * gap
            arrow(ax, (a0, Hd / 2), (a1, Hd / 2))
            ax.text((a0 + a1) / 2, Hd / 2 + 0.12, labels[k], ha='center', va='bottom',
                    fontsize=8)
    fig.savefig(os.path.join(HERE, 'two-thirds-distribution.pdf'), metadata=META)
    plt.close(fig)


# ------------------------------------------------------------------ Figure 4
def split():
    """Two old cells, of width 2r, in one period H, on cells of side r/40: the
    pattern after the new phase changes with finished columns of half-widths
    d_1, d_2, d_3 at r, 2r, 3r; after the slides (constant extension at the ends,
    then the end corrections); and after the reassembly, before the reserved
    columns are added. The middle picture is checked against table (3.6)."""
    px = 40                       # pixels per r
    r, a = px, px // 2
    H = 4 * px                    # four rows of height H/4 = r, drawn as squares
    n2 = 4                        # 2n with n = 2 old cells: seams i r, 1 <= i < 4
    d = {0: 0, 1: 6, 2: 3, 3: 8, 4: 0}       # half-widths d_i, in pixels
    W = n2 * r
    X, Y = np.meshgrid(np.arange(W), np.arange(H), indexing='ij')
    pH = (Y % H) < H // 2
    ph = (Y % (H // 2)) < H // 4
    old = pH ^ ((X // r) % 2 == 1)          # A_H xor (floor(2x/rho) mod 2)
    fin = np.zeros_like(old)
    for i in range(1, n2):
        fin |= np.abs(X + 0.5 - i * r) < d[i]
    S0 = np.where(fin, 2, old.astype(int))
    left = ((Y % H) < H // 4) | ((Y % H) >= 3 * H // 4)
    S1 = np.empty_like(S0)
    for y in range(H):
        sh = a if left[0, y] else -a
        src = np.arange(W) + sh
        end = int(S0[0, y]) if not left[0, y] else int(S0[W - 1, y])
        row = np.where((src >= 0) & (src < W), S0[np.clip(src, 0, W - 1), y], end)
        S1[:, y] = row
    # end corrections: at the left end the incoming (right-moving) rows, and at
    # the right end the incoming (left-moving) rows, are toggled
    new = ph ^ ((((2 * X + r) // (2 * r)) % 2) == 1)
    for y in range(H):
        xs = range(W - a, W) if left[0, y] else range(a)
        for x in xs:
            assert S1[x, y] != 2 and S1[x, y] != int(new[x, y])
            S1[x, y] = int(new[x, y])
    ordinary = S1 != 2
    assert np.array_equal(S1[ordinary], new[ordinary].astype(int)), 'slide pattern'
    # table (3.6): at l_j the finished half-width is d_{j+1} on the left-moving
    # rows and d_j on the right-moving rows
    xc = np.arange(W) + 0.5
    for j in range(n2):
        lj = (2 * j + 1) * r / 2
        near = np.abs(xc - lj) < r / 2
        for y in range(H):
            want = d[j + 1] if left[0, y] else d[j]
            assert np.sum(S1[near, y] == 2) == 2 * want, (j, y)
    S2 = np.where(np.zeros_like(old), 2, new.astype(int))
    for j in range(n2):
        lj = (2 * j + 1) * r / 2
        S2[np.abs(X + 0.5 - lj) < d[j + 1]] = 2
    gap = 2.1 * r
    fig = plt.figure(figsize=(6.0, 6.0 * (H + 0.35 * r) / (3 * W + 2 * gap + 4)))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-2, 3 * W + 2 * gap + 2)
    ax.set_ylim(-2, H + 0.3 * r)
    ax.set_aspect('equal')
    ax.axis('off')
    colors = {1: BLUE, 0: PALE, 2: MIX}
    for k, M in enumerate((S0, S1, S2)):
        x0 = k * (W + gap)
        draw_cells(ax, M, x0, 0, 1, colors)
        for y in (H // 4, H // 2, 3 * H // 4):
            ax.plot([x0, x0 + W], [y, y], color='white', linewidth=0.9)
        ax.add_patch(Rectangle((x0, 0), W, H, fill=False, edgecolor='#555555', linewidth=0.6))
        if k < 2:
            a0, a1 = x0 + W + 0.2 * gap, x0 + W + 0.8 * gap
            arrow(ax, (a0, H / 2), (a1, H / 2))
            ax.text((a0 + a1) / 2, H / 2 + 3, 'slides' if k == 0 else 'exchanges',
                    ha='center', va='bottom', fontsize=8)
    fig.savefig(os.path.join(HERE, 'two-thirds-split.pdf'), metadata=META)
    plt.close(fig)


if __name__ == '__main__':
    slide()
    print('slide: Lemma 2.4 checked at every pixel')
    step()
    print('step: the shifts and slides give the pattern of the next index')
    distribution()
    split()
    print('split: table (3.6) checked')
