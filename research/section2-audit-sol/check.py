#!/usr/bin/env python3
"""Run Section 2's moves on a grid of half-open cells, using cell centers."""

import argparse
from fractions import Fraction
from typing import NamedTuple


class Move(NamedTuple):
    kind: str
    x: int
    y: int
    width: int
    amount: int  # Downward distance for shifts. Signed quarter turns otherwise.

    def scaled_cost(self, side):
        # The common denominator for all costs is side**2.
        if self.kind == "shift":
            return 2 * self.amount * side
        return self.width**2


class Construction:
    def __init__(self, n, depth):
        self.n = n
        self.side = 2 * n**depth

    @staticmethod
    def shift(x, ell, w):
        return Move("shift", x + ell // 2, 0, ell // 2, w // 2)

    def turn(self, x, ell, w):
        for y in range(0, self.side, ell):
            yield Move("turn", x, y, ell, 1 if y % w < w // 2 else -1)

    def swap(self, x, ell):
        half = ell // 2
        for offset in (-half, half, 0, -half, half):
            for y in range(0, self.side, ell):
                quarter_turn = Move("turn", x + offset, y, ell, 1)
                yield quarter_turn
                yield quarter_turn

    def refine(self, a, w):
        # Two cells per finest column let us track each half separately.
        if w == 2:
            midpoint = a + w // 2
            yield Move("shift", midpoint, 0, self.side - midpoint, self.n * w // 2)
            return

        ell = w // self.n
        rightmost = a + (self.n - 1) * ell
        next_left = rightmost - ell
        yield self.shift(rightmost, ell, w)
        yield from self.turn(rightmost, ell, w)
        yield from self.refine(rightmost, ell)
        yield self.shift(next_left, ell, w)
        yield from self.turn(next_left, ell, w)
        for k in range(self.n - 1, 1, -1):
            x = a + (k - 1) * ell
            yield from self.swap(x, ell)
            yield from self.refine(x, ell)
            yield from self.swap(x, ell)
            yield from self.turn(x - ell, ell, w)
        yield from self.refine(a, ell)

    def direct(self, a, w):
        ell = w // self.n
        for x in range(a + w - ell, a - 1, -ell):
            yield self.shift(x, ell, w)
            yield from self.turn(x, ell, w)
            yield from self.refine(x, ell)


def apply(side, moves):
    """Return the grid of source cell IDs at the final cell locations."""
    grid = [list(range(y * side, (y + 1) * side)) for y in range(side)]
    for kind, x, y, width, amount in moves:
        right = x + width
        if kind == "shift":
            column = [row[x:right] for row in grid]
            for j, row in enumerate(grid):
                row[x:right] = column[(j + amount) % side]
        else:
            square = [row[x:right] for row in grid[y:y + width]]
            rotated = (zip(*reversed(square)) if amount == 1
                       else reversed(list(zip(*square))))
            for j, row in enumerate(rotated, y):
                grid[j][x:right] = row
    return grid


def verify_refine(construction, a, w, m):
    side = construction.side
    moves = list(construction.refine(a, w))
    cost = sum(move.scaled_cost(side) for move in moves)
    assert cost <= (construction.n + 23 * m) * w * side, ("(c)", a, w)
    grid = apply(side, moves)
    assert len({cell for row in grid for cell in row}) == side**2, ("bijection", a, w)
    right = a + w
    down = construction.n * w // 2
    for y, row in enumerate(grid):
        expect_right = ((y + down) % side) * side
        assert row[:a] == list(range(y * side, y * side + a)), ("(b) left", a, w, y)
        assert row[right:] == list(range(expect_right + right, expect_right + side)), ("(b) right", a, w, y)
        for cell in row[a:right]:
            src_y, src_x = divmod(cell, side)
            assert a <= src_x < right, ("preservation of D", a, w, y)
            assert (src_y % w < w // 2) == (y % 2 == 0), ("(a)", a, w, y)
    return grid, len(moves), Fraction(cost, side**2)


def verify_exchange(construction, x, ell, w):
    side = construction.side
    swap = list(construction.swap(x, ell))
    refine = list(construction.refine(x, ell))
    shift = construction.shift(x - ell, ell, w)
    exchanged = apply(side, swap + refine + swap)
    direct = apply(side, [shift] + refine)
    assert direct == apply(side, refine + [shift]), ("commutation", x, ell)
    swap_grid = apply(side, swap)
    right = x + ell
    half = ell // 2
    for y, row in enumerate(swap_grid):
        reflected_y = y // ell * ell + ell - 1 - y % ell
        for j, cell in enumerate(row):
            exchanged_half = x - half <= j < x or right <= j < right + half
            if exchanged_half:
                expected = reflected_y * side + 2 * x + ell - 1 - j
            else:
                expected = y * side + j
            assert cell == expected, ("swap geometry", x, ell, j, y)
        direct[y][right:right + half] = range(y * side + right, y * side + right + half)
    assert exchanged == direct, ("(2.2)", x, ell)


def check(n, depth):
    construction = Construction(n, depth)
    side = construction.side
    for m in range(depth + 1):
        w = 2 * n**m
        for a in range(0, side, w):
            grid, count, cost = verify_refine(construction, a, w, m)
            if m == 0:
                continue
            ell = w // n
            comparison = apply(side, construction.direct(a, w))
            for y in range(side):
                for cell, other in zip(grid[y][a:a + w], comparison[y][a:a + w]):
                    actual_occupied = cell // side % w < w // 2
                    direct_occupied = other // side % w < w // 2
                    assert actual_occupied == direct_occupied, ("(2.3)", a, w, y)
            for x in range(a + ell, a + w - ell, ell):
                verify_exchange(construction, x, ell, w)
    print(f"n={n:2} J={depth}  grid={side:3}x{side:<3}  moves={count:5}  "
          f"cost={str(cost):>6} <= {n + 23 * depth:3}  PASS")
    return construction


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="*", type=int, help="one pair n J (default: run the suite)")
    parser.add_argument("--moves", action="store_true", help="print the primitive moves for the given pair")
    args = parser.parse_args()
    if not args.case and not args.moves:
        for n, depth in ((2, 0), (2, 1), (2, 2), (2, 5), (4, 1), (4, 2), (4, 3), (6, 1), (6, 2), (8, 2)):
            check(n, depth)
        return
    if len(args.case) != 2 or args.case[0] < 2 or args.case[0] % 2 or args.case[1] < 0:
        parser.error("give n J with n even and at least 2 and J nonnegative")
    construction = check(*args.case)
    if args.moves:
        side = construction.side
        for number, (kind, x, y, width, amount) in enumerate(construction.refine(0, side), 1):
            location = f"x={Fraction(x, side)} width={Fraction(width, side)}"
            if kind == "shift":
                print(f"{number:4}  shift {location} down={Fraction(amount, side)}")
            else:
                direction = "CCW" if amount == 1 else "CW"
                print(f"{number:4}  turn  {location} y={Fraction(y, side)} {direction}")


if __name__ == "__main__":
    main()
