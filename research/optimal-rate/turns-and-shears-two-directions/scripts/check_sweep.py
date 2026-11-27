"""Exact cell permutations for the word in sweeping-parallel-bands.tex, sections 2-3.

Run with python3 scripts/check_sweep.py. A cell index denotes its open interior.
Every cut is a cell edge and every map is a rigid motion on each moved cell.
"""

from fractions import Fraction


def labelled_grid(size):
    return [list(range(x * size, (x + 1) * size)) for x in range(size)]


def shear(grid, left, right, up):
    for x in range(left, right):
        column = grid[x]
        grid[x] = column[-up:] + column[:-up]


def half_turn(grid, x, y, width, height):
    columns = [grid[i][y:y + height][::-1] for i in range(x, x + width)]
    for i in range(width):
        grid[x + i][y:y + height] = columns[width - 1 - i]


def quarter_turn_column(grid, left, side, base):
    size = len(grid)
    for bottom in range(0, size, side):
        clockwise = bottom % (base * side) < base * side // 2
        square = [col[bottom:bottom + side] for col in grid[left:left + side]]
        for i in range(side):
            if clockwise:
                new_column = [square[j][i] for j in reversed(range(side))]
            else:
                new_column = [square[j][side - 1 - i] for j in range(side)]
            grid[left + i][bottom:bottom + side] = new_column


def exchange(grid, end, side):
    # In each row turn the entire rectangle, then each of its three pieces.
    left = end - side // 2
    right = end + side
    size = len(grid)
    expected = grid[left:left + 2 * side]
    expected = [col[:] for col in (
        expected[-side // 2:] + expected[side // 2:-side // 2] + expected[:side // 2]
    )]
    for bottom in range(0, size, side):
        half_turn(grid, left, bottom, 2 * side, side)
        half_turn(grid, left, bottom, side // 2, side)
        half_turn(grid, end, bottom, side, side)
        half_turn(grid, right, bottom, side // 2, side)
    assert grid[left:left + 2 * side] == expected


def coupling(grid, period):
    # Phi = W^{-1}. grid[x][y] = W^{-1}(x,y), encoded by column and row.
    size = len(grid)
    radius = 2 * period
    offsets = [dy for dx in range(-radius, radius + 1)
               for dy in range(-radius, radius + 1) if dx * dx + dy * dy < radius**2]
    core_rows = range(size // 8, 3 * size // 8)
    # F consists of stripes, and E removes one whole black row from F.
    black = [y % period < period // 2 for y in range(size)]
    error_row = period // 2 - 1
    mixed = [black[y] and y != error_row for y in range(size)]
    assert Fraction(1, size) <= Fraction(1, 32)
    # Continuum disk discrepancy for E: the stripe chord bound plus one row.
    # The diameter is smaller than the gap between translates of that row.
    assert 2 * radius < size - 1
    assert Fraction(period, 6 * radius) + Fraction(2, 3 * radius) <= Fraction(1, 4)
    denom = len(offsets)
    outside = [sum(not black[(y + dy) % size] for dy in offsets) for y in range(size)]
    outside_e = [sum(not mixed[(y + dy) % size] for dy in offsets) for y in range(size)]
    assert all(denom <= 4 * k <= 3 * denom for k in outside_e)
    # All discrete disk kernels have both marginals uniform by translation.
    core = [column[y] % size for column in grid for y in core_rows]
    assert len(core) == size**2 // 4
    mass = Fraction(sum(outside[y] for y in core), size**2 * denom)
    mixed_mass = Fraction(sum(outside_e[y] for y in core), size**2 * denom)
    assert mixed_mass >= Fraction(1, 16)
    assert 0 < mixed_mass-mass <= Fraction(1, size)
    assert mass >= Fraction(1, 32)
    # Vertical distance on the inverse images gives the separation of every pair.
    assert min(min(y_out - y, size - (y_out - y))
               for y in core_rows for y_out in range(size // 2, size)) >= size // 8
    return mass


def check(base, levels):
    size = 8 * base**levels
    period = 8                         # units of one open mesh cell
    tau = period // 4
    grid = labelled_grid(size)
    separate = labelled_grid(size)
    # Sort the actual labels, measured in cells. Shear labels are odd.
    events = [(t, 0, 'shear', t, base * tau) for t in range(tau // 2, size, tau)]
    for level in range(levels):
        side = period * base**level
        for end in range(side, size + 1, side):
            first = end + side // 4
            events.append((first, 0, 'quarter', end, side))
            if end <= size - 2 * side:
                events.append((first, 1, 'exchange', end, side))
                events.append((end + 3 * side // 4, 0, 'exchange', end, side))
            else:
                events.append((first, 1, 'right shear', end, side))
            quarter_turn_column(separate, end - side, side, base)
            shear(separate, end - side // 2, end, base * side // 2)

    cost_units = 0                     # monetary unit = size^{-2}
    for _, _, kind, end, side in sorted(events):
        if kind == 'shear':
            shear(grid, end, size, side)
            cost_units += 2 * side * size
        elif kind == 'quarter':
            quarter_turn_column(grid, end - side, side, base)
            cost_units += (size // side) * side**2
        elif kind == 'exchange':
            exchange(grid, end, side)
            cost_units += (size // side) * ((2 * side)**2 + 3 * side**2)
        else:
            shear(grid, end - side // 2, end, base * side // 2)
            cost_units += base * side * size

    shifts = [None] * size
    seen = bytearray(size**2)
    for x, column in enumerate(grid):
        for y, initial in enumerate(column):
            assert not seen[initial]
            seen[initial] = 1
            px, py = divmod(initial, size)
            assert (py % period < period // 2) == (y < size // 2)
            qx, qy = divmod(separate[x][y], size)
            assert qx == px
            shift = (qy - py) % size
            assert shift % period == 0
            if shifts[px] is None:
                shifts[px] = shift
            assert shifts[px] == shift
    assert all(seen)
    cost = Fraction(cost_units, size**2)
    assert cost < 2 * base + 15 * levels + 3
    print(f'B={base}, J={levels}: {size**2} cells, W^(-1)(A_1)=A_h, cost {cost}')
    if levels == 2:
        print(f'  inverse coupling: exact grid mass {coupling(grid, period)} at kappa=1/4')


def fine_scale():
    # A second word in the scale range of (1). A full half turn is followed
    # by a vertical 0 or 1/2 displacement on alternating half-periods of x,
    # a horizontal h/4 displacement on a quarter-height strip and a full
    # quarter turn. The last turn carries disks onto disks.
    eps, h, kappa = Fraction(1, 2**32), Fraction(1, 2**36), Fraction(1, 4)
    for row in range(4):                # the four y intervals of length 1/4
        primitive = [Fraction(0)]
        for col in range(4):            # the four x intervals of length h/4
            before_h = (col - (row == 0)) % 4
            before_v = (row - 2 * (before_h >= 2)) % 4
            black = before_v >= 2       # image of A_1 after the half turn
            primitive.append(primitive[-1] + h/4 * (black - Fraction(1, 2)))
        assert primitive[-1] == 0 and max(primitive)-min(primitive) == h/4
    # Every horizontal chord contributes at most h/4 in absolute value.
    assert h/(6*eps) < Fraction(1,2)-kappa  # use pi > 3
    cost = 2 + 1/h + h/2
    assert cost >= kappa*32/6400            # 16 < L = 32 log 2 < 32 and log L > 1
    print('Theorem at epsilon=2^-32: all disks certified by one exact stripe period')


if __name__ == '__main__':
    for params in ((8, 1), (12, 1), (8, 2)):
        check(*params)
    fine_scale()
