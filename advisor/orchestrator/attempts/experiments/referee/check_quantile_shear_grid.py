"""Recompute the open-ball 85th percentile in Neon's smooth step-shear test."""
from pathlib import Path
import sys

import numpy as np


def exact_grid_log_quantile(n, d1):
    # The centers are on the regular n x n grid in row-major (x,y) order.
    coord = np.indices((n, n)).reshape(2, -1).T
    diff = np.abs(coord[:, None, :] - coord[None, :, :])
    diff = np.minimum(diff, n - diff)
    sq = np.sum(diff**2, axis=2)
    eps = 1 / n
    best = np.ones(n * n)
    for count in np.unique(sq[0]):
        # A shell at radius 1/4 cannot enter any admissible open ball.
        if 16 * count >= n * n:
            break
        mask = sq <= count
        samples = d1[mask].reshape(n * n, -1)
        rank = (17 * samples.shape[1] + 19) // 20 - 1
        q = np.partition(samples, rank, axis=1)[:, rank]
        # Right-hand radius limit when the shell enters.
        best = np.maximum(best, (q + eps) / (np.sqrt(count) / n + eps))
    return np.log(best).mean()


def main():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "neon"))
    import probe_2d_extremal_and_dual as worker

    for n in (8, 16, 24, 32):
        x, y = worker.build_grid(n)
        speed = 0.25 * np.tanh(np.sin(2 * np.pi * y) / (0.5 / n))
        k, d0, d1, _ = worker.compute_K_eps_and_dual(x, y, (x + speed) % 1, y, 1 / n)
        sampled, _, _ = worker.compute_quantile_L85(d0, d1, 1 / n)
        print(f"{n:2d} K={k:.7f} sampled={sampled:.7f} exact={exact_grid_log_quantile(n, d1):.7f}")


if __name__ == "__main__":
    main()
