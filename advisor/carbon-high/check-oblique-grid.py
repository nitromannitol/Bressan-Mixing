"""Check Carbon's four-direction experiment on the torus at unit action.

The lattice search uses constant square pixels. Its selected binary colors
are also evaluated under the continuum step shears, where the final colors
are constant on four triangles per pixel.
"""

import argparse
import math

import numpy as np
from scipy.special import exp1


DIRECTIONS = [(1, 0), (0, 1), (1, 1), (1, -1)] * 8
TRIANGLE_CENTROIDS = [(3, 1), (5, 3), (3, 5), (1, 3)]  # In sixths of a cell.


def pullback_word(side, pixel_shift, centroid=None):
    x, y = np.indices((side, side))
    indices = x * side + y
    word = indices
    for step, (a, b) in enumerate(DIRECTIONS):
        offset = 0
        if centroid is not None:
            u, v = centroid
            offset = (b * u - a * v) // 6
        start = int(step * 0.381966 * side) % side
        active = (b * x - a * y + offset - start) % side < side // 2
        shift = pixel_shift * active
        word = word[(x - a * shift) % side, (y - b * shift) % side]
    assert np.unique(word).size == indices.size
    return word.ravel()


def triangle_coefficients(side):
    nodes, weights = np.polynomial.legendre.leggauss(16)
    t = (nodes + 1) / 4
    w = weights * t / 2
    q = np.fft.fftfreq(side)

    def bottom(horizontal, vertical):
        return (np.sinc(2 * horizontal[:, None] * t) * w) @ np.exp(
            2j * np.pi * t[:, None] * vertical
        )

    triangles = [
        bottom(q, q),
        bottom(q, -q).T,
        bottom(-q, -q),
        bottom(-q, q).T,
    ]
    square = np.outer(np.sinc(q), np.sinc(q))
    np.testing.assert_allclose(sum(triangles), square, atol=2e-14, rtol=0)
    return square, triangles


def select_color(word, multiplier):
    side = multiplier.shape[0]
    inverse = np.argsort(word)
    rng = np.random.default_rng(314)
    seed = rng.choice([-1.0, 1.0], size=word.size)
    best, best_value = seed, -1.0

    def apply_energy_operator(color):
        image = color.reshape(side, side)
        return np.fft.ifft2(multiplier * np.fft.fft2(image)).real.ravel()

    for sign in (1, -1):
        current = seed.copy()
        for step in range(25):
            binary = np.where(current >= 0, 1.0, -1.0)
            moved = binary[word]
            value = np.mean(moved * apply_energy_operator(moved)) - np.mean(
                binary * apply_energy_operator(binary)
            )
            if abs(value) > best_value:
                best, best_value = binary, abs(value)
            gradient = apply_energy_operator(current[word])[inverse] - apply_energy_operator(
                current
            )
            vertex = np.where(sign * gradient >= 0, 1.0, -1.0)
            fraction = 0.5 if step < 12 else 1.0
            current = (1 - fraction) * current + fraction * vertex
    return best


def report(side):
    pixel_shift = side // 96
    action = 2 * pixel_shift * sum(a * a + b * b for a, b in DIRECTIONS) / side
    assert 0 < action <= 1
    word = pullback_word(side, pixel_shift)
    continuum_words = [
        pullback_word(side, pixel_shift, centroid) for centroid in TRIANGLE_CENTROIDS
    ]

    frequencies = np.fft.fftfreq(side) * side
    radius_squared = np.pi**2 * (frequencies[:, None] ** 2 + frequencies[None, :] ** 2)
    lower, upper = 8 / side, 0.25
    scale_length = math.log(upper / lower)
    heat = np.empty_like(radius_squared)
    nonzero = radius_squared > 0
    heat[nonzero] = (
        exp1(lower**2 * radius_squared[nonzero])
        - exp1(upper**2 * radius_squared[nonzero])
    ) / 2
    heat[~nonzero] = scale_length

    square, triangles = triangle_coefficients(side)
    color = select_color(word, scale_length - square**2 * heat)

    def spectrum(colors):
        return np.fft.fft2(colors.reshape(side, side)) / side**2

    initial = square * spectrum(color)
    lattice = square * spectrum(color[word])
    actual = sum(
        coefficients * spectrum(color[permutation])
        for coefficients, permutation in zip(triangles, continuum_words)
    )

    def increment(terminal):
        return float(np.sum(heat * (np.abs(initial) ** 2 - np.abs(terminal) ** 2)) / 4)

    disagreement = np.mean(
        [np.mean(color[permutation] != color[word]) for permutation in continuum_words]
    )
    alias_bound = scale_length * math.exp(-(np.pi * lower * side / 2) ** 2) / 2
    print(
        f"n={side:3d} action={action:.6f} "
        f"lattice={increment(lattice):+.8f} continuum={increment(actual):+.8f} "
        f"color disagreement={disagreement:.6f} alias bound={alias_bound:.2e}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", type=int, nargs="*", default=[96, 192, 384])
    args = parser.parse_args()
    for n in args.sides:
        if n < 96 or n % 2:
            parser.error("grid sides must be even and at least 96")
        report(n)
