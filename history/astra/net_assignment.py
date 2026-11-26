"""Search slab slides on an even grid, optimizing the pair plan by assignment.

Run with /usr/bin/python3 (NumPy and SciPy). Each slide moves a slab by one
cell. The sequence length n/2 gives continuum shear action one. The logarithm
uses a regularizer of 0.1 grid cell. Sequence optimization is heuristic.
"""

import argparse
from itertools import product

import numpy as np
from scipy.optimize import linear_sum_assignment


class SlideSearch:
    def __init__(self, n):
        if n < 4 or n % 2:
            raise ValueError("n must be even and at least four")
        self.n = n
        self.cells = np.arange(n * n, dtype=np.int32)
        self.x, self.y = np.divmod(self.cells, n)
        delta = np.minimum(np.arange(n), n - np.arange(n))
        self.log_dist = np.log(0.1 + np.hypot(delta[:, None], delta[None, :]))
        self.original = self.pair_log(self.cells[:, None], self.cells)
        self.gates = []
        self.descriptions = []
        for axis in (0, 1):
            transverse = self.y if axis == 0 else self.x
            widths = range(1, n // 2 + 1) if n <= 8 else sorted({1, n // 8, n // 4, n // 2})
            for width in widths:
                for cut in range(n):
                    active = (transverse - cut) % n < width
                    for sign in (-1, 1):
                        dx = sign * active if axis == 0 else 0
                        dy = sign * active if axis == 1 else 0
                        self.gates.append(((self.x + dx) % n) * n + (self.y + dy) % n)
                        self.descriptions.append((axis, width, cut, sign))
        self.gates = np.asarray(self.gates, dtype=np.int32)

    def pair_log(self, p, q):
        return self.log_dist[(self.x[p] - self.x[q]) % self.n,
                             (self.y[p] - self.y[q]) % self.n]

    def endpoint(self, sequence):
        image = self.cells
        for gate in sequence:
            image = self.gates[gate, image]
        return image

    def best_plan(self, sequence):
        image = self.endpoint(sequence)
        gain = self.original[np.ix_(image, image)] - self.original
        rows, partners = linear_sum_assignment(gain, maximize=True)
        return gain[rows, partners].mean(), partners

    def improve_sequence(self, sequence, partners):
        # A candidate at site i lies between a fixed prefix and a fixed suffix.
        suffix = [None] * (len(sequence) + 1)
        suffix[-1] = self.cells
        for i in range(len(sequence) - 1, -1, -1):
            suffix[i] = suffix[i + 1][self.gates[sequence[i]]]
        prefix = self.cells
        for i, old_gate in enumerate(sequence):
            best_gate = old_gate
            current_image = suffix[i + 1][self.gates[old_gate, prefix]]
            best_value = self.pair_log(current_image, current_image[partners]).mean()
            for start in range(0, len(self.gates), 32):
                candidates = suffix[i + 1][self.gates[start:start + 32, prefix]]
                values = self.pair_log(candidates, candidates[:, partners]).mean(axis=1)
                j = int(values.argmax())
                if values[j] > best_value + 1e-12:
                    best_gate, best_value = start + j, values[j]
            sequence[i] = best_gate
            prefix = self.gates[best_gate, prefix]

    def run(self, rounds, seed):
        rng = np.random.default_rng(seed)
        horizontal = self.descriptions.index((0, self.n // 2, 0, 1))
        vertical = self.descriptions.index((1, self.n // 2, 0, 1))
        stages = self.n // 2
        seeds = {
            "one_shear": [horizontal] * stages,
            "two_shears": [horizontal] * (stages // 2) + [vertical] * (stages - stages // 2),
            "alternating": [horizontal, vertical] * (stages // 2) + [horizontal] * (stages % 2),
            "random": rng.integers(0, len(self.gates), size=stages).tolist(),
        }
        for name, sequence in seeds.items():
            start_value, partners = self.best_plan(sequence)
            value = start_value
            for _ in range(rounds):
                self.improve_sequence(sequence, partners)
                new_value, partners = self.best_plan(sequence)
                if new_value < value - 1e-10:
                    raise RuntimeError("best-response objective decreased")
                if new_value <= value + 1e-10:
                    break
                value = new_value
            print(f"{self.n:3d}  {name:12s}  {start_value:.8f}  {value:.8f}", flush=True)

    def exhaust_small_grid(self):
        if self.n > 6:
            raise ValueError("exhaustive search is implemented for n=4 or 6")
        # Conjugate by translations, reflections, and a coordinate swap so
        # the first slide is horizontal, positive, and starts at row zero.
        remaining = self.n // 2 - 1
        best, best_sequence = -1.0, None
        for width in range(1, self.n // 2 + 1):
            first = self.descriptions.index((0, width, 0, 1))
            for rest in product(range(len(self.gates)), repeat=remaining):
                sequence = (first,) + rest
                value, _ = self.best_plan(sequence)
                if value > best + 1e-12:
                    best, best_sequence = value, sequence
        moves = [self.descriptions[i] for i in best_sequence]
        print(f"{self.n:3d}  exhaustive    {best:.8f}  {moves}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[8, 16, 24, 32])
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=20261123)
    parser.add_argument("--exhaustive", action="store_true")
    options = parser.parse_args()
    print("  n  sequence      initial       after search", flush=True)
    for size in options.sizes:
        search = SlideSearch(size)
        if options.exhaustive:
            search.exhaust_small_grid()
        else:
            search.run(options.rounds, options.seed)
