"""Compare the nominal and true costs in Carbon's mixed-map assignment test."""

from math import hypot, pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linear_sum_assignment


# The two polar derivative columns have lengths |omega + r omega'| and |omega|.
VORTEX_FACTOR = 2 * quad(lambda s: s * hypot(1 - s, 1 - 2 * s), 0, 1)[0]
DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, -1))


def torus_distances(points):
    gaps = points[:, None] - points
    gaps -= np.rint(gaps)
    return np.linalg.norm(gaps, axis=-1)


def build_word(rng, epsilon, length=24):
    budgets = rng.random(length)
    budgets /= budgets.sum()
    word = []
    for index, budget in enumerate(budgets):
        kind = index % 3
        if kind == 0:
            direction = DIRECTIONS[(index // 3) % len(DIRECTIONS)]
            frequency = 2 ** int(rng.integers(0, 6))
            word.append(("step", budget, (direction, frequency, rng.random())))
        elif kind == 1:
            radius = np.exp(rng.uniform(np.log(2 * epsilon), np.log(0.25)))
            word.append(("vortex", budget, (radius, rng.random(2))))
        else:
            frequency = max(1, round(1 / (4 * epsilon * 2 ** int(rng.integers(0, 4)))))
            word.append(("sine", budget, (index % 2, frequency)))
    return word


def word_endpoint(initial, word, corrected):
    points = initial.copy()
    total_action = 0.0
    for kind, budget, data in word:
        if kind == "step":
            direction, frequency, phase = data
            a, b = direction
            cost = budget if corrected else 2 * budget
            phase_value = frequency * (points @ np.array(direction) + phase)
            amplitude = cost / (4 * frequency * (a * a + b * b))
            points += amplitude * np.sign(np.sin(2 * pi * phase_value))[:, None] * (-b, a)
        elif kind == "vortex":
            radius, center = data
            cost = budget if corrected else VORTEX_FACTOR * budget
            relative = points - center
            relative -= np.rint(relative)
            radii = np.linalg.norm(relative, axis=1)
            inner = radii < radius
            angle = cost / (VORTEX_FACTOR * pi * radius**2) * (1 - radii[inner] / radius)
            cs, sn = np.cos(angle), np.sin(angle)
            x, y = relative[inner].T
            points[inner] = center + np.column_stack((cs * x - sn * y, sn * x + cs * y))
        else:
            axis, frequency = data
            cost = budget
            points[:, 1 - axis] += cost / (4 * frequency) * np.sin(
                2 * pi * frequency * points[:, axis]
            )
        points %= 1
        total_action += cost
    return points, total_action


def score(initial_distance, endpoint, epsilon):
    final_distance = torus_distances(endpoint)
    cost = np.maximum(0, np.log((final_distance + epsilon) / (initial_distance + epsilon)))
    rows, columns = linear_sum_assignment(-cost)
    return float(cost[rows, columns].mean())


def main():
    print(f"Circular linear-profile cost factor: {VORTEX_FACTOR:.9f}")
    print("cutoff       max nominal score    max unit-action score    nominal action range")
    for power in (6, 9, 12, 15):
        epsilon = 2.0 ** -power
        nominal_scores, corrected_scores, nominal_actions = [], [], []
        for trial in range(12):
            rng = np.random.default_rng(100 + trial)
            initial = rng.random((512, 2))
            word = build_word(rng, epsilon)
            distance = torus_distances(initial)
            nominal, nominal_action = word_endpoint(initial, word, corrected=False)
            corrected, corrected_action = word_endpoint(initial, word, corrected=True)
            assert abs(corrected_action - 1) < 1e-12
            nominal_actions.append(nominal_action)
            nominal_scores.append(score(distance, nominal, epsilon))
            corrected_scores.append(score(distance, corrected, epsilon))
        print(
            f"2^-{power:<2d}          {max(nominal_scores):.6f}"
            f"                 {max(corrected_scores):.6f}"
            f"         [{min(nominal_actions):.6f}, {max(nominal_actions):.6f}]"
        )


if __name__ == "__main__":
    main()
