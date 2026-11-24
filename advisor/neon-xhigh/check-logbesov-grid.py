"""Check Neon's strip-shift experiment with a cell-averaged continuum kernel."""

import numpy as np


def lag_kernel(size, epsilon):
    positions = np.arange(size) / size
    lengths = np.minimum(positions, 1 - positions)
    radii = np.hypot(lengths[:, None], lengths[None, :])
    return (radii + epsilon) ** -2


def cell_average_kernel(size, subdivisions):
    """Midpoint integration in both cells, reduced to their offset difference."""
    kernel = lag_kernel(size * subdivisions, 1 / size)
    for axis in (0, 1):
        average = np.zeros_like(kernel)
        for lag in range(1 - subdivisions, subdivisions):
            weight = (subdivisions - abs(lag)) / subdivisions**2
            average += weight * np.roll(kernel, lag, axis=axis)
        kernel = average
    return kernel[::subdivisions, ::subdivisions].copy()


def multiplier(kernel):
    spectrum = np.fft.fft2(kernel).real
    return 2 / kernel.size * (spectrum[0, 0] - spectrum)


def energy(color, spectrum):
    transform = np.fft.fft2(color) / color.size
    return float(np.sum(spectrum * np.abs(transform) ** 2))


def move_strip(color, axis, start, width, step):
    moved = color.copy()
    strip = (start + np.arange(width)) % color.shape[0]
    if axis == 0:
        moved[:, strip] = np.roll(color[:, strip], step, axis=0)
    else:
        moved[strip, :] = np.roll(color[strip, :], step, axis=1)
    return moved


def greedy(color, spectrum, seed):
    """Reproduce the worker's candidate draws, keeping the winning endpoint."""
    size = color.shape[0]
    rng = np.random.default_rng(seed)
    fixed = [
        (axis, start, size // 2, direction)
        for axis in (0, 1)
        for start in range(0, size, max(1, size // 8))
        for direction in (1, -1)
    ]
    current = energy(color, spectrum)
    for _ in range(size // 2):
        candidates = fixed + [
            (
                int(rng.integers(0, 2)),
                int(rng.integers(0, size)),
                int(rng.integers(1, size)),
                int(rng.choice((-1, 1))),
            )
            for _ in range(60)
        ]
        current_color = color
        for move in candidates:
            candidate = move_strip(current_color, *move)
            candidate_energy = energy(candidate, spectrum)
            if candidate_energy > current:
                current = candidate_energy
                color = candidate
    return color


def check_small_grid():
    size = 4
    q = 3
    pattern = np.random.default_rng(4).integers(0, 2, size=(size, size))
    sampled_pattern = pattern.repeat(q, axis=0).repeat(q, axis=1)
    direct = energy(sampled_pattern, multiplier(lag_kernel(size * q, 1 / size)))
    averaged = energy(pattern, multiplier(cell_average_kernel(size, q)))
    assert abs(direct - averaged) < 1e-12


def main():
    check_small_grid()
    print("n   color        nodal gain   same word, avg   avg optimized   refinement")
    for size in (8, 16, 32, 64):
        nodal = multiplier(lag_kernel(size, 1 / size))
        averaged = multiplier(cell_average_kernel(size, 16))
        refined = multiplier(cell_average_kernel(size, 32))
        x, y = np.indices((size, size))
        cases = [
            ("half band", 1.0 * (y < size // 2), 1),
            ("4x4 blocks", 1.0 * ((x // 4 + y // 4) % 2), 6),
        ]
        for label, initial, seed in cases:
            nodal_end = greedy(initial, nodal, seed)
            continuum_end = greedy(initial, averaged, seed)
            assert initial.sum() == nodal_end.sum() == continuum_end.sum()
            gain_nodal = energy(nodal_end, nodal) - energy(initial, nodal)
            gain_same_word = energy(nodal_end, refined) - energy(initial, refined)
            gain_average = energy(continuum_end, refined) - energy(initial, refined)
            gain_once = energy(continuum_end, averaged) - energy(initial, averaged)
            print(
                f"{size:2d}  {label:11s}  {gain_nodal:10.6f}  "
                f"{gain_same_word:14.6f}  {gain_average:14.6f}  "
                f"{abs(gain_once - gain_average):10.6f}"
            )


if __name__ == "__main__":
    main()
