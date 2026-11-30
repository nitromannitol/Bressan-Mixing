"""Check the recursive construction on exact grids of square cells."""

from dataclasses import dataclass
from fractions import Fraction
from heapq import merge

import numpy as np


@dataclass(frozen=True)
class Move:
    position: int
    kind: str
    left: int
    right: int
    distance: int = 0
    period: int = 0


def construction(n, J, size):
    """Yield the moves of Ψ_J in order, using integer cell coordinates."""
    assert n >= 4 and n % 4 == 0 and J >= 0 and size % (8 * n**J) == 0

    def moves(depth, left, width):
        if depth == 0:
            for eighths in (7, 5, 3, 1):
                t = left + eighths * width // 8
                yield Move(t, "line shift", t, size, distance=n * width // 4)
            return

        side = width // n
        for column in reversed(range(n)):
            start = left + column * side
            end = start + side
            if column >= n - 2:
                yield Move(end, "shift", end - side // 2, end, distance=width // 2)
                yield Move(end, "turn", start, end, period=width)

            copy = moves(depth - 1, start, side)
            if 0 < column < n - 1:
                first = end - side // 4
                second = end - 3 * side // 4
                swap_left = start - side // 2
                swap_right = end + side // 2
                interruptions = (
                    Move(first, "swap", swap_left, swap_right),
                    Move(second, "swap", swap_left, swap_right),
                    Move(second, "turn", start - side, start, period=width),
                )
                # Merge gives the interruptions priority at equal positions.
                yield from merge(interruptions, copy, key=lambda move: -move.position)
            else:
                yield from copy

    yield from moves(J, 0, size)


def half_turns(grid, left, right, side):
    """Half turn every square in the strip and return the cost in grid units."""
    tiles = grid[left:right].reshape((right - left) // side, side, -1, side)
    tiles[:] = tiles[:, ::-1, :, ::-1].copy()
    return 2 * (right - left)


def apply(grid, move):
    """Apply one move and return its cost in units of 1/grid.shape[0]."""
    left, right = move.left, move.right
    if move.kind in ("shift", "line shift"):
        grid[left:right] = np.roll(grid[left:right], -move.distance, axis=1)
        return 2 * move.distance

    if move.kind == "swap":
        side = (right - left) // 2
        gap_left = left + side // 2
        gap_right = right - side // 2
        return (
            half_turns(grid, left, right, 2 * side)
            + half_turns(grid, left, gap_left, side // 2)
            + half_turns(grid, gap_left, gap_right, side)
            + half_turns(grid, gap_right, right, side // 2)
        )

    assert move.kind == "turn"
    side = right - left
    for y in range(0, grid.shape[1], side):
        square = grid[left:right, y:y + side]
        ccw = y % move.period < move.period // 2
        # The axes are (x, y), with y increasing upward.
        assert np.all(square[:side // 2] == ccw), (move, y)
        assert np.all(square[side // 2:] != ccw), (move, y)
        square[:] = np.rot90(square, 1 if ccw else -1).copy()
    return side


def check(n, J):
    size = 8 * n**J
    y = np.arange(size)
    grid = np.broadcast_to(y < size // 2, (size, size)).copy()
    line_cost = other_cost = 0
    previous_position = size
    line_positions = []
    for move in construction(n, J, size):
        assert move.position <= previous_position
        previous_position = move.position
        cost = apply(grid, move)
        if move.kind == "line shift":
            line_positions.append(move.position)
            line_cost += cost
        else:
            other_cost += cost

    assert line_positions == list(range(size - 1, 0, -2))
    assert np.all(grid == (y % 8 < 4)), (n, J)
    assert line_cost == 2 * n * size
    assert Fraction(other_cost, size) == J * (19 - Fraction(32, n))
    cost = Fraction(line_cost + other_cost, size)
    print(f"n={n}, J={J}, grid={size}x{size}, cost={cost}")


if __name__ == "__main__":
    for J in (1, 2, 3):
        check(4, J)
