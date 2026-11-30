"""Run with n and J to emit the moves, or with no arguments to check a suite.

Coordinates and distances are in grid cells, with y increasing upwards.
A shift lists left edge, right edge, downward distance. A turn lists left edge,
bottom edge, side length. Each command is one move from Section 1.
"""

import argparse
import sys
from fractions import Fraction


def sequence(n, j, a, w, grid_size):
    if j == 0:
        yield "shift", a + w // 2, grid_size, n * w // 2
        return

    ell = w // n

    def edge(k):
        return a + (k - 1) * ell

    def quarter_turns(k):
        for y in range(0, grid_size, ell):
            direction = "ccw" if y % w < w // 2 else "cw"
            yield direction, edge(k), y, ell

    def prepare(k):
        x = edge(k)
        yield "shift", x + ell // 2, x + ell, w // 2
        yield from quarter_turns(k)

    def exchange(k):
        x = edge(k)
        left, right = x - ell // 2, x + ell // 2
        for b in (left, right, x, left, right):
            for y in range(0, grid_size, ell):
                yield "ccw", b, y, ell
                yield "ccw", b, y, ell

    yield from prepare(n)
    yield from sequence(n, j - 1, edge(n), ell, grid_size)
    yield from prepare(n - 1)
    for k in range(n - 1, 1, -1):
        yield from exchange(k)
        yield from sequence(n, j - 1, edge(k), ell, grid_size)
        yield from exchange(k)
        yield from quarter_turns(k - 1)
    yield from sequence(n, j - 1, edge(1), ell, grid_size)


def apply(grid, move):
    kind, a, b, s = move
    size = len(grid)
    if kind == "shift":
        column = [row[a:b] for row in grid]
        for y, row in enumerate(grid):
            row[a:b] = column[(y + s) % size]
        return 2 * s * size

    square = [row[a:a + s] for row in grid[b:b + s]]
    if kind == "ccw":
        square.reverse()
    turned = list(zip(*square))
    if kind == "cw":
        turned.reverse()
    for y, row in enumerate(turned, start=b):
        grid[y][a:a + s] = row
    return s * s


def check(requested_n, j, widths=1, column=0, emit=False):
    n = requested_n + requested_n % 2
    w = 2 * n**j
    size = widths * w
    a = column * w
    grid = [list(range(y * size, (y + 1) * size)) for y in range(size)]
    if emit:
        print(f"# {size} x {size} grid, period {w // n**j} cells")
    cost_units = 0
    for move in sequence(n, j, a, w, size):
        if emit:
            print(*move)
        cost_units += apply(grid, move)

    h = w // n**j
    for y, row in enumerate(grid):
        filled = y % h < h // 2
        assert all((source // size % w < w // 2) == filled for source in row[a:a + w])
        assert row[:a] == list(range(y * size, y * size + a))
        shifted_y = (y + n * w // 2) % size
        assert row[a + w:] == list(range(shifted_y * size + a + w, (shifted_y + 1) * size))
    cost = Fraction(cost_units, size**2)
    assert cost == Fraction(w, size) * (n + (23 - Fraction(40, n)) * j)
    print(f"n={requested_n} (using {n}), j={j}, column={column}/{widths}, "
          f"grid={size}x{size}, period={Fraction(h, size)}, cost={cost}",
          file=sys.stderr if emit else sys.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("J", type=int, nargs="?")
    args = parser.parse_args()
    if args.n is None and args.J is None:
        for n, j in ((2, 0), (2, 1), (2, 4), (2, 7), (4, 1), (4, 2),
                     (4, 3), (4, 4), (6, 2), (6, 3), (8, 2), (3, 2), (5, 2)):
            check(n, j)
        check(4, 2, widths=4, column=1)
        check(6, 1, widths=6, column=2)
    elif args.n is None or args.J is None or args.n < 1 or args.J < 0:
        parser.error("supply a positive n and a nonnegative J")
    else:
        check(args.n, args.J, emit=True)


if __name__ == "__main__":
    main()
