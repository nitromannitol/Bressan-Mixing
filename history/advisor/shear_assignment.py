"""Compute sharp net log expansion for shears on a periodic grid.

Usage on Suna: /usr/bin/python3 advisor/shear_assignment.py
NumPy and SciPy are required. Distances use the flat two-dimensional torus.
"""

import argparse
from math import asinh, hypot, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linear_sum_assignment


def circle_distance(k, n):
    k = np.mod(k, n)
    return np.minimum(k, n - k)


def max_assignment(gain):
    rows, cols = linear_sum_assignment(gain, maximize=True)
    return float(gain[rows, cols].mean())


def row_optimum(shift, *, continuous_horizontal=False):
    """Optimize over row pairs. One shift unit is a horizontal grid spacing."""
    shift = np.asarray(shift)
    if shift.ndim != 1 or not shift.size:
        raise ValueError("Supply one shift for each row.")
    if not (continuous_horizontal or np.issubdtype(shift.dtype, np.integer)):
        raise ValueError("A profile must give an integer cell shift for each row.")
    if not np.issubdtype(shift.dtype, np.number) or not np.isrealobj(shift) or not np.isfinite(shift).all():
        raise ValueError("Shifts must be finite real numbers.")
    n = len(shift)
    rows = np.arange(n)
    v = circle_distance(rows[:, None] - rows, n).astype(float)
    delta = circle_distance(shift[:, None] - shift, n)
    # Continuous horizontal coordinates allow the cap n/2 even on odd grids.
    half_width = n / 2 if continuous_horizontal else n // 2
    lag = np.minimum(half_width - delta, (np.hypot(delta, 2 * v) - delta) / 2)
    gain = np.zeros((n, n))
    active = delta > 0
    choices = (lag,) if continuous_horizontal else (np.floor(lag), np.ceil(lag))
    for h in choices:
        gain[active] = np.maximum(
            gain[active],
            np.log(np.hypot(h[active] + delta[active], v[active])
                   / np.hypot(h[active], v[active])),
        )
    return max_assignment(gain)


def full_optimum(shift):
    """Independent full assignment on all lattice points, using actual images."""
    n = len(shift)
    x, y = np.indices((n, n)).reshape(2, -1)
    v = circle_distance(y[:, None] - y, n)
    before = np.hypot(circle_distance(x[:, None] - x, n), v)
    image = (x + shift[y]) % n
    after = np.hypot(circle_distance(image[:, None] - image, n), v)
    np.fill_diagonal(before, 1)
    np.fill_diagonal(after, 1)
    return max_assignment(np.maximum(0, np.log(after / before)))


def slab_continuum(displacement):
    if not 0 <= displacement <= 0.5:
        raise ValueError("Use a nonnegative circle displacement of at most 1/2.")
    if displacement == 0:
        return 0.0
    cap = 0.5 - displacement
    split = sqrt(0.5 * cap)

    def gain(v):
        if v <= split:
            return asinh(displacement / (2 * v))
        return log(hypot(0.5, v) / hypot(cap, v))

    return 2 * sum(quad(gain, left, right, epsabs=1e-12)[0]
                   for left, right in ((0, split), (split, 0.5))
                   if left < right)


def check_unequal_strips(rng):
    n = 256
    print("action  strips  equal grid  largest of six unequal grids  sharp continuum")
    for action, strips in ((0.5, 4), (1, 4), (1, 8), (2, 8)):
        delta = int(action * n / strips)
        bound = asinh(action / 2) + action / 2 * asinh(2 / action)
        levels = np.arange(strips) % 2 * delta
        values = [row_optimum(np.repeat(levels, n // strips))]
        for _ in range(6):
            cuts = np.sort(rng.choice(np.arange(1, n), strips - 1, replace=False))
            widths = np.diff(np.r_[0, cuts, n])
            values.append(row_optimum(np.repeat(levels, widths)))
        if max(values) > bound + 1e-10:
            raise AssertionError("A lifted grid plan exceeds the two-valued bound")
        print(f"{action:6.2f}  {strips:6d}  {values[0]:10.5f}  "
              f"{max(values[1:]):27.5f}  {bound:15.5f}")


def search_profiles():
    """Compare attainable gains for multilevel shears of total variation one."""
    rng = np.random.default_rng(46261)
    n = 128
    best = (-1.0, 0, 0)
    for count in (4, 6, 8, 12, 16):
        row_group = np.arange(n) * count // n
        groups = np.arange(count)
        for trial in range(70):
            if trial < 30:
                levels = groups % 2 + (trial / 120) * rng.normal(size=count)
            elif trial < 45:
                levels = np.cumsum(rng.normal(size=count))
            else:
                levels = groups % 2 + 0.35 * np.sin(2 * pi * groups / count + trial)
            profile = levels[row_group]
            action = np.abs(profile - np.roll(profile, 1)).sum()
            shifts = n * (profile - profile.min()) / action
            gain = row_optimum(shifts, continuous_horizontal=True)
            if gain > best[0]:
                best = (gain, count, trial)
    print("350 profiles on 128 rows. Best attained gain %.8f, %d strips, trial %d." % best)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search-profiles", action="store_true",
                        help="Also run the seeded unit-variation multilevel search.")
    args = parser.parse_args()
    rng = np.random.default_rng(20261123)
    checks = 0
    max_difference = 0.0
    for n in (4, 5, 6, 8, 9, 12):
        profiles = [rng.integers(n, size=n) for _ in range(6)]
        profiles += [np.zeros(n, dtype=int), np.arange(n),
                     np.where(np.arange(n) < n // 2, n // 2, 0)]
        for shift in profiles:
            difference = abs(full_optimum(shift) - row_optimum(shift))
            max_difference = max(max_difference, difference)
            checks += 1
            if difference > 2e-12:
                raise AssertionError((n, shift.tolist(), difference))
    print(f"{checks} full-versus-row assignments; largest difference {max_difference:.2e}")

    assert abs(slab_continuum(0.5) - (log(2) / 2 + pi / 4)) < 1e-10
    print("     D    n=64    n=256    n=512   continuum")
    for displacement in (1 / 64, 1 / 16, 1 / 4, 1 / 2):
        values = []
        exact = slab_continuum(displacement)
        for n in (64, 256, 512):
            shift = np.where(np.arange(n) < n // 2, round(n * displacement), 0)
            value = row_optimum(shift)
            if value > exact + 1e-10:
                raise AssertionError("Grid plan exceeds the continuum optimum")
            values.append(value)
        print(f"{displacement:6.4f}  " + "  ".join(f"{v:.5f}" for v in [*values, exact]))
    check_unequal_strips(rng)
    if args.search_profiles:
        search_profiles()


if __name__ == "__main__":
    main()
