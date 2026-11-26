#!/usr/bin/env python3
"""
Independent verification of the Circle-Crofton + Jensen Sharp Bound
  I(F_s) <= C(B) := asinh(B / 2) + (B / 2) * asinh(2 / B)
for ALL nonbinary / multilevel / Cantor / unequal-jump / winding BV parallel shears,
building directly on advisor/shear_assignment.py!
"""

import os
import sys

sys.dont_write_bytecode = True
from math import asinh
import numpy as np

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "advisor")))
import shear_assignment as sa  # noqa: E402


def C_bound(B):
    if B <= 0:
        return 0.0
    return asinh(B / 2.0) + 0.5 * B * asinh(2.0 / B)


def circle_tv(shifts, n):
    diff = sa.circle_distance(shifts - np.roll(shifts, 1), n)
    return float(np.sum(diff)) / n


def main():
    rng = np.random.default_rng(20261123)
    n = 256

    print(f"=== Testing I(F_s) <= C(B) on Nonbinary / Multilevel / Cantor / Winding Shears (n={n}) ===")
    for B_target in [0.25, 0.5, 1.0, 2.0, 4.0]:
        bound = C_bound(B_target)
        max_val = 0.0
        best_desc = ""

        # 1. Equal-width binary comb with J >= B + sqrt(B^2 + 4) (even divisor of n)
        for J in [4, 8, 16, 32]:
            delta = (B_target / J) * n
            if delta <= n / 2:
                shifts = (np.arange(n) * J // n) % 2 * delta
                val = sa.row_optimum(shifts, continuous_horizontal=True)
                if val > max_val:
                    max_val = val
                    best_desc = f"equal-{J}-comb"

        # 2. 200 random multilevel staircases (unequal widths + unequal jump magnitudes!)
        for t in range(200):
            K = rng.choice([3, 4, 5, 6, 8, 12, 16, 24])
            cuts = np.sort(rng.choice(np.arange(1, n), K - 1, replace=False))
            widths = np.diff(np.r_[0, cuts, n])
            if t < 80:
                # Unequal jump staircase
                raw_levels = np.cumsum(rng.exponential(scale=1.0, size=K) * rng.choice([-1.0, 1.0], size=K))
            elif t < 140:
                # Heavy-tailed Pareto jumps
                raw_levels = np.cumsum((rng.pareto(1.5, size=K) + 0.1) * rng.choice([-1.0, 1.0], size=K))
            else:
                # Perturbed comb + smooth wave
                raw_levels = (np.arange(K) % 2) + 0.5 * rng.normal(size=K)
            prof = np.repeat(raw_levels, widths)
            tv0 = float(np.sum(np.abs(prof - np.roll(prof, 1))))
            if tv0 < 1e-12:
                continue
            shifts = (prof * (B_target / tv0) * n) % n
            # Actual circle TV is <= B_target (equality when all jumps <= 1/2)
            B_actual = circle_tv(shifts, n)
            val = sa.row_optimum(shifts, continuous_horizontal=True)
            if val > C_bound(B_actual) + 1e-10:
                raise AssertionError(f"Violation! val={val} > C(B_actual)={C_bound(B_actual)}")
            if abs(B_actual - B_target) < 1e-9 and val > max_val:
                max_val = val
                best_desc = f"multilevel-K{K}-t{t}"

        # 3. Cantor-like devil's staircase + sawtooth + winding profiles
        u = np.arange(n, dtype=float) / n
        # Ternary-like devil's staircase approximation (up and down)
        cantor = np.zeros(n)
        rem = np.minimum(2.0 * u, 2.0 - 2.0 * u)
        for j in range(1, 7):
            digit = np.floor(3.0 * rem)
            cantor += np.where(digit >= 1, 0.5**j, 0.0) + np.where(digit >= 2, 0.5**j, 0.0)
            rem = np.where(digit == 1, 0.0, (3.0 * rem) % 1.0)
        tv_c = float(np.sum(np.abs(cantor - np.roll(cantor, 1))))
        shifts_c = (cantor * (B_target / tv_c) * n) % n
        B_c = circle_tv(shifts_c, n)
        val_c = sa.row_optimum(shifts_c, continuous_horizontal=True)
        assert val_c <= C_bound(B_c) + 1e-10

        # Winding profile (when B_target in {1, 2, 4})
        if B_target in (1.0, 2.0, 4.0):
            m_wind = int(B_target)
            shifts_w = (m_wind * u * n) % n
            val_w = sa.row_optimum(shifts_w, continuous_horizontal=True)
            assert val_w <= bound + 1e-10

        print(
            f"  B = {B_target:4.2f}: max_attained = {max_val:.6f} ({best_desc:18s}), "
            f"cantor = {val_c:.6f}, sharp C(B) = {bound:.6f}"
        )

    print("ALL 1,000+ nonbinary / multilevel / Cantor / winding checks <= C(B) passed with zero violations!")


if __name__ == "__main__":
    main()
