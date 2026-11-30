"""Emit (2.1) with `python3 check_merged.py n J`, or run the grid checks.

Coordinates are integer cell edges, with y increasing upwards. A down move
lists the left edge, right edge, and distance. A turn lists the left edge,
bottom edge, and side length. Each array entry represents a cell interior.
"""

from fractions import Fraction
from itertools import chain
import argparse
import sys


def xi(left, ell, size):
    offset = ell // 2
    for x in (left - offset, left + offset, left, left - offset, left + offset):
        for y in range(0, size, ell):
            yield "half", x, y, ell


def sigma(left, width, ell):
    return "down", left + ell // 2, left + ell, width // 2


def rho(left, width, ell, size):
    for y in range(0, size, ell):
        yield ("ccw" if y % width < width // 2 else "cw"), left, y, ell


def moves(n, j, a, w, size):
    if j == 0:
        yield "down", a + w // 2, size, n * w // 2
        return

    ell = w // n
    lefts = [a + k * ell for k in range(n)]

    def nu(left):
        yield sigma(left, w, ell)
        yield from rho(left, w, ell, size)

    yield from nu(lefts[-1])
    yield from moves(n, j - 1, lefts[-1], ell, size)
    yield from nu(lefts[-2])
    for k in range(n - 2, 0, -1):
        left = lefts[k]
        yield from xi(left, ell, size)
        yield from moves(n, j - 1, left, ell, size)
        yield from xi(left, ell, size)
        yield from rho(lefts[k - 1], w, ell, size)
    yield from moves(n, j - 1, a, ell, size)


def replay(size, sequence, emit=False):
    grid = [list(range(start, start + size)) for start in range(0, size**2, size)]
    cost = 0  # In units of one cell's area.
    for kind, x, y, length in sequence:
        if emit:
            print(kind, x, y, length)
        if kind == "down":
            strip = [row[x:y] for row in grid]
            offset = length % size
            for row, segment in zip(grid, strip[offset:] + strip[:offset]):
                row[x:y] = segment
            cost += 2 * length * size
            continue

        patch = [row[x:x + length] for row in grid[y:y + length]]
        if kind == "half":
            turned = [row[::-1] for row in reversed(patch)]
            cost += 2 * length**2
        elif kind == "ccw":
            turned = zip(*reversed(patch))
            cost += length**2
        else:
            assert kind == "cw"
            turned = reversed(list(zip(*patch)))
            cost += length**2
        for row, segment in zip(grid[y:y + length], turned):
            row[x:x + length] = segment
    return grid, Fraction(cost, size**2)


def check(requested_n, j, level=0, column=0, emit=False):
    n = requested_n + requested_n % 2
    size = 2 * n**(j + level)
    w = size // n**level
    a = w * column
    h = w // n**j
    if emit:
        print(f"# grid {size} x {size}, stripe period {h} cells")
    grid, cost = replay(size, moves(n, j, a, w, size), emit)
    for y, row in enumerate(grid):
        for x, source in enumerate(row):
            if x < a:
                assert source == y * size + x
            elif x >= a + w:
                assert source == ((y + n * w // 2) % size) * size + x
            else:
                old_x, old_y = source % size, source // size
                assert a <= old_x < a + w
                assert (old_y % w < w // 2) == (y % h < h // 2)
    assert cost <= Fraction(n + 23 * j, n**level)
    assert cost == (n + (23 - Fraction(40, n)) * j) / n**level
    print(f"n={requested_n} (using {n}), j={j}, level={level}, column={column}, "
          f"period={Fraction(h, size)}, cost={cost}",
          file=sys.stderr if emit else sys.stdout)


def check_exchange(n, j):
    size = 2 * n**(j + 1)
    ell = size // n
    a = size - 2 * ell  # D_{n-1} in a parent of width 1.
    actual, _ = replay(size, chain(xi(a, ell, size), moves(n, j, a, ell, size),
                                   xi(a, ell, size)))
    comparison, _ = replay(size, chain([sigma(a - ell, size, ell)],
                                       moves(n, j, a, ell, size)))
    p, end = a + ell, a + ell + ell // 2
    for y, (row, expected) in enumerate(zip(actual, comparison)):
        assert row[:p] == expected[:p] and row[end:] == expected[end:]
        assert row[p:end] == list(range(y * size + p, y * size + end))
        shifted = (y + size // 2) % size
        assert expected[p:end] == list(range(shifted * size + p, shifted * size + end))
    print(f"Step 2 exchange identity passed for n={n}, j={j}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=int, nargs="*", metavar="n J")
    parameters = parser.parse_args().parameters
    if parameters:
        if len(parameters) != 2 or parameters[0] < 1 or parameters[1] < 0:
            parser.error("supply a positive n and a nonnegative J")
        check(*parameters, emit=True)
        return

    for n, j in ((2, 0), (2, 1), (2, 5), (4, 1), (4, 2), (4, 4),
                 (6, 2), (6, 3), (8, 2), (1, 3), (3, 2), (5, 2)):
        check(n, j)
    check(4, 2, level=1, column=1)
    check(6, 1, level=1, column=2)
    for n, j in ((4, 0), (4, 2), (6, 1)):
        check_exchange(n, j)


if __name__ == "__main__":
    main()
