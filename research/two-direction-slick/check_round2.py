"""Exact cell-center checks of the four least-solution maps in RESULT2.md."""

from collections import defaultdict
from itertools import product
from random import Random


def edge_offsets(side, word, point):
    # Positions denote centers (x + 1/2, y + 1/2) in cell units.
    x, y = point
    vertical, horizontal = [], []
    for axis, lo, hi, shift in word:
        transverse = x if axis == "V" else y
        left, right = transverse - lo, transverse - hi
        step = shift * (left // side - right // side)
        if axis == "V":
            vertical.extend((left, right))
            y += step
        else:
            horizontal.extend((left, right))
            x += step
    return vertical, horizontal


def least_image(side, orbits, v_weights, h_weights, p, q):
    k = 9 * p * q
    k_v, k_h = k * sum(v_weights), k * sum(h_weights)
    determinant = side**2 - k_v * k_h
    assert determinant > 0
    fibers = defaultdict(list)
    for point, (vertical, horizontal) in orbits.items():
        a = [d // side for d in vertical]
        b = [d // side for d in horizontal]
        u = point[0] - k * sum(w * t for w, t in zip(h_weights, b))
        v = point[1] - k * sum(w * t for w, t in zip(v_weights, a))
        # Put the parameter and the tests into the same lattice representative.
        m = (side * u + k_h * v) // determinant
        n = (k_v * u + side * v) // determinant
        key = (u - side * m + k_h * n, v + k_v * m - side * n)
        ordered = tuple(p * (t - m) for t in a) + tuple(q * (t - n) for t in b)
        fibers[key].append((point, ordered))

    # Compute the coordinatewise minima over actual orbits, independently
    # of the integer iteration. Each minimum must occur in its own fiber.
    assert len(fibers) == determinant
    image = set()
    for entries in fibers.values():
        least = tuple(map(min, zip(*(state for _, state in entries))))
        points = [point for point, state in entries if state == least]
        assert len(points) == 1
        image.add(points[0])
    assert len(image) == determinant
    return image


def near_jumps(side, offsets, weights, radius2):
    period = 2 * side
    for offset, weight in zip(offsets, weights):
        center = 2 * offset + 1
        first = (center - radius2 + period - 1) // period
        last = (center + radius2) // period
        for j in range(first, last + 1):
            yield abs(center - period * j), weight


def removed(side, offsets, weights, radius2, sign):
    return sum(w * sign * (d // side - (d - sign * radius2) // side)
               for d, w in zip(offsets, weights))


def check_word(side, word):
    v_weights = [w for axis, _, _, s in word if axis == "V" for w in (abs(s), abs(s))]
    h_weights = [w for axis, _, _, s in word if axis == "H" for w in (abs(s), abs(s))]
    v_total, h_total = sum(v_weights), sum(h_weights)
    orbits = {point: edge_offsets(side, word, point)
              for point in product(range(side), repeat=2)}
    images = {(p, q): least_image(side, orbits, v_weights, h_weights, p, q)
              for p, q in product((-1, 1), repeat=2)}

    # Write R = 2a and S = 2b in cell units. A witness must satisfy
    # R <= 4H(1 + S/side), S <= 4V(1 + R/side), by counting edge copies.
    vh = v_total * h_total
    r_limit = (4 * h_total * side**2 + 16 * vh * side) // (side**2 - 16 * vh)
    witnessed = set()
    for point, (vertical, horizontal) in orbits.items():
        jumps = defaultdict(int)
        for distance, weight in near_jumps(side, vertical, v_weights, r_limit):
            jumps[distance] += weight
        v_near = 0
        for r in sorted(jumps):
            # It suffices to shrink R to its last included edge and enlarge S
            # to the maximum allowed by the vertical inequality.
            v_near += jumps[r]
            s = 4 * v_near
            h_near = sum(w for _, w in near_jumps(side, horizontal, h_weights, s))
            if 4 * h_near < r:
                continue
            witnessed.add(point)
            p_choices = [p for p in (-1, 1)
                         if 8 * removed(side, vertical, v_weights, r, p) >= s]
            q_choices = [q for q in (-1, 1)
                         if 8 * removed(side, horizontal, h_weights, s, q) >= r]
            assert p_choices and q_choices
            assert all(point not in images[p, q] for p, q in product(p_choices, q_choices))
    return len(witnessed)


if __name__ == "__main__":
    cases = [
        (83, [("V", 0, 16, 2), ("H", 0, 23, 1)]),
        (83, [("H", 78, 94, -1), ("V", 80, 95, 1), ("H", 79, 96, 1)]),
        (83, [("V", 9, 92, 3)]),
        (83, [("H", 40, 95, -4)]),
        (89, [("V", 85, 109, -20), ("H", 87, 112, -1)]),
        (89, [("H", 85, 109, 20), ("V", 87, 112, 1)]),
        (83, [("H", 79, 97, -1), ("V", 75, 91, 2),
              ("V", 75, 91, -2), ("H", 79, 97, 1)]),
    ]
    rng = Random(20261130)
    for side in (55,) + (83,) * 7:
        word = []
        for axis in "VHHVVH":
            lo = rng.randrange(side)
            word.append((axis, lo, lo + rng.randrange(1, side), rng.choice((-1, 1))))
        cases.append((side, word))
    witnesses = sum(check_word(side, word) for side, word in cases)
    print(len(cases), "words,", 4 * len(cases), "maps,", sum(s*s for s, _ in cases),
          "starting cells,", witnesses, "witnessed cells")
