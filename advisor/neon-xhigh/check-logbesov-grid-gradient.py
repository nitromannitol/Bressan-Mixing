"""Check the gradient in Neon's Hardy-space log-Besov grid experiment."""

import numpy as np
from scipy.special import exp1


def grid_operators(size):
    freq = np.fft.fftfreq(size) * size
    kx, ky = np.meshgrid(freq, freq, indexing="ij")
    multipliers = (2j * np.pi * kx, 2j * np.pi * ky)

    def apply(field, multiplier):
        return np.fft.ifft2(multiplier * np.fft.fft2(field)).real

    coefficients = 8 * np.pi**2 * (kx**2 + ky**2)
    heat_symbol = np.zeros_like(coefficients)
    nz = coefficients > 0
    heat_symbol[nz] = (
        2 * np.log(size) - exp1(coefficients[nz] / size**2) + exp1(coefficients[nz])
    )

    def gradient(field):
        return tuple(apply(field, multiplier) for multiplier in multipliers)

    def heat(field):
        return apply(field, heat_symbol)

    def divergence(field):
        return sum(
            apply(component, multiplier)
            for component, multiplier in zip(field, multipliers)
        )

    return gradient, heat, divergence


def check(size, radius, name):
    gradient, heat, divergence = grid_operators(size)
    axis = np.arange(size) / size - 0.5
    x, y = np.meshgrid(axis, axis, indexing="ij")
    gaussian = np.exp(-(x**2 + y**2) / (2 * radius**2))
    if name == "vortex":
        dx, dy = gradient(gaussian)
        velocity = (-dy, dx)
    elif name == "quadrupole":
        dx, dy = gradient(x * y * gaussian / radius**2)
        velocity = (-dy, dx)
    else:
        profile = np.exp(-y**2 / (2 * radius**2))
        velocity = (profile - profile.mean(), np.zeros_like(profile))

    squared_gradient = sum(
        entry**2 for component in velocity for entry in gradient(component)
    )
    variation = np.mean(np.sqrt(squared_gradient))
    velocity = tuple(component / variation for component in velocity)
    rng = np.random.default_rng(42)
    color = np.sign(rng.standard_normal((size, size)))

    def directional_derivative(field):
        return sum(
            component * derivative
            for component, derivative in zip(velocity, gradient(field))
        )

    def objective(field):
        return -2 * np.mean(field * directional_derivative(heat(field)))

    common = directional_derivative(heat(color))
    worker_gradient = -2 * (common - heat(directional_derivative(color)))
    velocity_times_color = tuple(component * color for component in velocity)
    exact_gradient = -2 * (common - heat(divergence(velocity_times_color)))
    difference = exact_gradient - worker_gradient
    relative_error = np.linalg.norm(difference) / np.linalg.norm(exact_gradient)

    direction = rng.standard_normal(color.shape)
    if relative_error > 1e-8:
        direction = difference
    direction /= np.sqrt(np.mean(direction**2))
    # The quadratic objective makes this centered difference exact in arithmetic.
    increment = 0.01
    finite_difference = (
        objective(color + increment * direction)
        - objective(color - increment * direction)
    ) / (2 * increment)
    exact_slope = float(np.mean(exact_gradient * direction))
    worker_slope = float(np.mean(worker_gradient * direction))
    assert abs(finite_difference - exact_slope) < 1e-9 * (1 + abs(exact_slope))
    if name == "jet":
        assert relative_error < 1e-10

    print(
        f"{size:3d}  {name:10s}  {relative_error:8.3f}  "
        f"{finite_difference:12.6f}  {worker_slope:12.6f}"
    )


def main():
    print("  n  velocity      relative error   exact slope  worker slope")
    for size in (64, 128):
        for name in ("vortex", "quadrupole", "jet"):
            check(size, 0.08, name)


if __name__ == "__main__":
    main()
