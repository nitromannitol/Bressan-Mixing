"""Check the recursive Section 2 construction on cells of side 1/N."""

from collections import Counter
from fractions import Fraction
from functools import partial

import numpy as np


# The first array index increases to the right, the second upwards.
# Each move acts in place and returns its cost in units of 1/N**2.
def shift(left, right, down, cells):
    cells[left:right] = np.roll(cells[left:right], -down, axis=1)
    return 2 * down * len(cells)


def half_turns(left, side, cells):
    cost = 0
    for bottom in range(0, len(cells), side):
        square = cells[left:left + side, bottom:bottom + side]
        square[:] = square[::-1, ::-1].copy()
        cost += 2 * side**2
    return cost


def swap(edge, width, cells):
    half = width // 2
    right_half = edge - half
    partner = edge + width
    cost = half_turns(right_half, 2 * width, cells)
    for left, side in ((right_half, half), (edge, width), (partner, half)):
        cost += half_turns(left, side, cells)
    return cost


def turn(left, width, n, cells):
    cost = 0
    for row, bottom in enumerate(range(0, len(cells), width)):
        square = cells[left:left + width, bottom:bottom + width]
        left_half, right_half = square[:width // 2], square[width // 2:]
        ccw = row % n < n // 2
        if ccw:
            assert left_half.all() and not right_half.any()
        else:
            assert right_half.all() and not left_half.any()
        square[:] = np.rot90(square, 1 if ccw else -1).copy()
        cost += width**2
    return cost


def _construction(n, J, N):
    """Return (position, kind, move) in decreasing order of position."""
    assert n >= 4 and n % 4 == 0 and J >= 1 and N % (8 * n**J) == 0
    epsilon = N // n**J
    moves = []
    for t in range(epsilon // 8, N, epsilon // 4):
        moves.append((t, "line", partial(shift, t, N, n * epsilon // 4)))

    def copies(left, side, depth):
        if depth == 0:
            return
        width = side // n
        for k in range(n):
            start = left + k * width
            edge = start + width
            close = edge + width // 4
            if k < n - 2:
                exchange = partial(swap, edge, width)
                moves.append((edge + 3 * width // 4, "swap", exchange))
                moves.append((close, "swap", exchange))
            else:
                direct = partial(shift, edge - width // 2, edge, side // 2)
                moves.append((close, "direct", direct))
            moves.append((close, "turn", partial(turn, start, width, n)))
            copies(start, width, depth - 1)

    copies(0, N, J)
    # The rightmost column acts at a position beyond its parent's right edge.
    # At a shared position the swap back or direct shift precedes the turn.
    return sorted(moves, key=lambda move: (-move[0], move[1] == "turn"))


def check(n, J):
    N = 8 * n**J
    heights = np.arange(N)
    cells = np.broadcast_to(heights < N // 2, (N, N)).copy()
    charged = Counter()
    for _, kind, move in _construction(n, J, N):
        charged[kind] += move(cells)

    period = N // n**J
    assert np.all(cells == (heights % period < period // 2))
    costs = {kind: Fraction(units, N**2) for kind, units in charged.items()}
    assert costs["line"] == 2 * n
    assert costs["swap"] == 16 * Fraction(n - 2, n) * J
    assert costs["direct"] == 2 * J
    assert costs["turn"] == J
    total = sum(costs.values())
    assert total == 2 * n + (19 - Fraction(32, n)) * J
    return total


if __name__ == "__main__":
    for J in (1, 2, 3):
        cost = check(4, J)
        print(f"n = 4, J = {J}, exact stripes of period 1/{4**J}, cost {cost}")
