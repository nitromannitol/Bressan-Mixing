"""Check Section 2 on whole grid cells. Run python3 check_grid.py [n J]."""

import argparse
from fractions import Fraction

import numpy as np


class Grid:
    # The first index is height, increasing upwards. Costs are in units of
    # one cell's area, so shifts as well as turns have integer costs.
    def __init__(self, cells):
        self.cells = cells
        self.size = cells.shape[0]
        self.cost = 0

    def shift(self, left, right, down):
        strip = self.cells[:, left:right]
        strip[:] = np.roll(strip, -down, axis=0)
        self.cost += 2 * down * self.size

    def quarter_turn(self, squares, counterclockwise):
        # Each of the last two axes ranges over one side of a square.
        k = -1 if counterclockwise else 1
        squares[:] = np.rot90(squares, k, axes=(-2, -1)).copy()
        self.cost += squares.size

    def exchange(self, left, side):
        # 'left' is the left edge of R. The five stacks of squares realize
        # the first and last pairs, the middle pair, then the two pairs again.
        middle = left + side // 2
        for x in (left, left + side, middle, left, left + side):
            squares = self.cells[:, x:x + side].reshape(-1, side, side)
            self.quarter_turn(squares, True)
            self.quarter_turn(squares, True)

    def refine(self, left, side, period):
        # Inspect the input before turning. At low heights the left half
        # must be occupied, at high heights the right half.
        squares = self.cells[:, left:left + side].reshape(
            self.size // period, period // side, side, side
        )
        low, high = np.split(squares, 2, axis=1)
        half = side // 2
        if not (low[..., :half].all() and not low[..., half:].any()
                and high[..., half:].all() and not high[..., :half].any()):
            raise AssertionError(f"wrong occupied half at x={left}, side={side}")
        self.quarter_turn(low, True)
        self.quarter_turn(high, False)


def check_exchange():
    """Identify the image of every cell, including the cells in the middle."""
    size, side, left = 32, 8, 4
    labels = np.arange(size * size).reshape(size, size)
    grid = Grid(labels.copy())
    grid.exchange(left, side)
    y, x = np.indices(labels.shape)
    in_r = (left <= x) & (x < left + side // 2)
    in_p = (left + 3 * side // 2 <= x) & (x < left + 2 * side)
    # The outside rectangles rotate halfway into each other's places.
    source_x = 2 * left + 2 * side - 1 - x
    source_y = (y // side) * side + side - 1 - y % side
    expected = labels.copy()
    outside_pair = in_r | in_p
    expected[outside_pair] = labels[source_y[outside_pair], source_x[outside_pair]]
    np.testing.assert_array_equal(grid.cells, expected)
    grid.exchange(left, side)
    np.testing.assert_array_equal(grid.cells, labels)


def schedule(grid, fine, m, levels):
    # Assemble the moves by line position, independently of a recursive
    # call stack. At a common position the larger column acts first: its
    # insertion falls between two parts of the smaller sequence.
    size = grid.size
    moves = []
    for t in range(fine // 8, size, fine // 4):
        moves.append((t, fine, grid.shift, (t, size, m * fine // 4)))

    side = fine
    for _ in range(levels):
        width = m * side
        for parent in range(0, size, width):
            for index in range(m):
                x = parent + index * side
                if index >= m - 2:
                    moves.append((x + side, width, grid.shift,
                                  (x + side // 2, x + side, width // 2)))
                    moves.append((x + side, width, grid.refine, (x, side, width)))
                if 0 < index < m - 1:
                    strips = (x - side // 2, side)
                    moves.append((x + 3 * side // 4, width, grid.exchange, strips))
                    moves.append((x + side // 4, width, grid.exchange, strips))
                    moves.append((x + side // 4, width, grid.refine,
                                  (x - side, side, width)))
        side = width

    return sorted(moves, key=lambda move: (-move[0], -move[1]))


def check(n, levels):
    m = 4 * ((n + 3) // 4)
    fine = 8  # Cells per final period. All strip edges are grid lines.
    size = fine * m**levels
    y = np.arange(size)[:, None]
    grid = Grid(np.broadcast_to(y < size // 2, (size, size)).copy())
    for _, _, operation, args in schedule(grid, fine, m, levels):
        operation(*args)

    stripes = np.broadcast_to(y % fine < fine // 2, (size, size))
    np.testing.assert_array_equal(grid.cells, stripes)
    cost = Fraction(grid.cost, size**2)
    # Two direct shifts per parent, one tiling by turns, two exchanges
    # for each of its m-2 interior subcolumns.
    expected_cost = 2 * m + levels * (3 + Fraction(20 * (m - 2), m))
    if cost != expected_cost or cost > 23 * (n + levels):
        raise AssertionError(f"cost {cost}, expected {expected_cost}")
    print(f"n={n:2}  J={levels}  grid={size}x{size}  "
          f"period=1/{m**levels}  cost={cost}  OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=int, nargs="*", metavar="N")
    args = parser.parse_args()
    cases = [(1, 1), (2, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4),
             (5, 1), (5, 2), (8, 2), (9, 1), (12, 2)]
    if args.parameters:
        if len(args.parameters) != 2 or min(args.parameters) < 1:
            parser.error("supply two positive integers n and J")
        cases = [tuple(args.parameters)]
    check_exchange()
    for n, levels in cases:
        check(n, levels)
