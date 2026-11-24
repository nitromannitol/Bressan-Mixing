"""Reproduce the finite checks of Neon's grid experiments."""

from itertools import permutations, product


def check_refinement():
    colors = {}
    for x, y in product(range(4), repeat=2):
        blue = y < 2
        y = (y + 2 * (x // 2)) % 4
        x = (x + 2 * (y % 2)) % 4
        y = (y + x % 2) % 4
        colors[x, y] = blue

    assert not colors[0, 1] and not colors[0, 2]
    print("At the proposed second checkerboard stage, cells (0,1) and (0,2) are both white.")


def check_localized_baker_period():
    for side in (8, 16):
        initial = list(product(range(side), repeat=2))
        points = initial[:]
        period = 2 * (side.bit_length() - 1)
        for step in range(period):
            points = [
                ((2 * x + y % 2) % side, y // 2 + side // 2 * (2 * x // side))
                for x, y in points
            ]
            if step + 1 < period:
                assert points != initial
        assert points == initial
        print(f"The localized grid map of side {side} has period {period}.")


def displacement(source, target):
    return tuple((a - b + 2) % 4 - 2 for a, b in zip(source, target))


def check_transport_derivative():
    points = set(product(range(4), repeat=2))
    blue = sorted(((0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3)))
    white = sorted(points.difference(blue))
    edges = []
    for source in blue:
        row = []
        for target in white:
            dx, dy = displacement(source, target)
            speed = int(source[1] < 2) - int(target[1] < 2)
            row.append((dx * dx + dy * dy, dx * speed))
        edges.append(row)

    # The optimal log-cost assignments have six unit edges and two diagonals.
    # A seven-unit assignment has a remaining squared distance of at least 5.
    diagonal_signature = (1, 1, 1, 1, 1, 1, 2, 2)
    active_scores = []
    best_squared_distances = None
    for permutation in permutations(range(8)):
        selected = [edges[i][j] for i, j in enumerate(permutation)]
        signature = tuple(sorted(squared for squared, _ in selected))
        if best_squared_distances is None or signature < best_squared_distances:
            best_squared_distances = signature
        if signature == diagonal_signature:
            assert all(speed == 0 for squared, speed in selected if squared == 1)
            active_scores.append(sum(speed for _, speed in selected))
    assert best_squared_distances == (1, 1, 1, 1, 1, 1, 1, 5)
    assert len(active_scores) == 28
    assert min(active_scores) == -2 and -1 in active_scores
    print("Optimal grid matchings have distinct slopes. The envelope has the least active slope.")


if __name__ == "__main__":
    check_refinement()
    check_localized_baker_period()
    check_transport_derivative()
