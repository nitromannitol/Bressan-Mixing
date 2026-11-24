"""Audit Neon's alternating-shear assignment values and symmetric dual."""

from fractions import Fraction

import numpy as np
from scipy.optimize import linear_sum_assignment


def distance_matrix(size):
    x, y = np.indices((size, size)).reshape(2, -1)
    dx = np.abs(x[:, None] - x)
    dy = np.abs(y[:, None] - y)
    return np.hypot(np.minimum(dx, size - dx), np.minimum(dy, size - dy)) / size


def van_der_corput(index):
    value = Fraction()
    denominator = 2
    while index:
        index, bit = divmod(index, 2)
        value += Fraction(bit, denominator)
        denominator *= 2
    return value


def end_permutation(size, word):
    images = np.arange(size**2)
    for axis, start, width, displacement in word:
        x, y = np.divmod(images, size)
        if axis == 0:
            x = (x + displacement * ((y - start) % size < width)) % size
        else:
            y = (y + displacement * ((x - start) % size < width)) % size
        images = size * x + y
    assert np.unique(images).size == size**2
    return images


def assignment(distance, images, epsilon):
    cost = np.maximum(
        0, np.log((distance[np.ix_(images, images)] + epsilon) / (distance + epsilon))
    )
    rows, matching = linear_sum_assignment(-cost)
    assert np.array_equal(rows, np.arange(len(rows)))
    value = cost[rows, matching].mean()
    return value, cost, matching


def symmetric_dual(cost, matching):
    """Use residual edge constraints, keeping column potentials in column order."""
    rows = np.arange(cost.shape[0])
    chosen = cost[rows, matching]
    edge = chosen[None, :] - cost[:, matching]
    row_potential = np.zeros(rows.size)
    for _ in rows:
        updated = np.minimum(row_potential, np.min(row_potential[:, None] + edge, axis=0))
        settled = np.max(np.abs(updated - row_potential)) < 1e-12
        row_potential = updated
        if settled:
            break

    column_potential = np.empty_like(row_potential)
    column_potential[matching] = chosen - row_potential
    violation = cost - row_potential[:, None] - column_potential[None, :]
    assert np.max(violation) < 2e-12
    assert np.max(np.abs(violation[rows, matching])) < 2e-12
    potential = (row_potential + column_potential) / 2
    assert potential.min() >= -2e-12
    assert np.max(cost - potential[:, None] - potential[None, :]) < 2e-12
    assert abs(2 * potential.mean() - chosen.mean()) < 2e-12
    return potential


def main():
    print(" n   step sum   fixed      sweep      oscillate  single     dyadic")
    for size in (8, 16, 24, 32):
        half = size // 2
        distance = distance_matrix(size)
        words = [
            [(0, 0, half, 1)],
            [(k % 2, 0, half, 1) for k in range(half)],
            [(k % 2, (2 * k) % size, half, 1) for k in range(half)],
            [(k % 2, 0, half, (-1) ** (k // 2)) for k in range(half)],
            [(0, 0, half, half)],
            [(k % 2, int(size * van_der_corput(k + 1)), half, 1) for k in range(half)],
        ]
        results = [assignment(distance, end_permutation(size, word), 1 / size) for word in words]
        values = [value for value, _, _ in results]
        values[0] *= half
        print(f"{size:2d}   " + "   ".join(f"{value:.6f}" for value in values))
        if size == 16:
            _, cost, matching = results[1]
            potential = symmetric_dual(cost, matching)
            # Pairing the matched-order column vector directly with the row
            # vector would reduce the supposed symmetric potential to this.
            wrong = cost[np.arange(len(matching)), matching] / 2
            wrong_violation = np.max(cost - wrong[:, None] - wrong[None, :])
            assert wrong_violation > 0.1
            print(
                f"     n=16 dual agrees at {2 * potential.mean():.6f}; "
                f"worker column-order violation {wrong_violation:.6f}"
            )


if __name__ == "__main__":
    main()
