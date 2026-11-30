"""Check the planar marking construction on exact unit cells."""

from itertools import product
from random import Random


def move(word, start):
    # (x, y) denotes the center (x + 1/2, y + 1/2).
    x, y = start
    used = set()
    near_v, near_h = [], []
    for i, (axis, cut, d) in enumerate(word):
        transverse = x if axis == "V" else y
        if transverse < cut:
            continue
        used.add(i)
        distance2 = 2 * (transverse - cut) + 1
        if axis == "V":
            y += d
            near_v.append((distance2, abs(d)))
        else:
            x += d
            near_h.append((distance2, abs(d)))
    return used, near_v, near_h


def label_offset(word, marked):
    x = sum(6 * abs(word[i][2]) for i in marked if word[i][0] == "H")
    y = sum(6 * abs(word[i][2]) for i in marked if word[i][0] == "V")
    return x, y


def replay(word, label, reverse):
    marked = set()
    while True:
        dx, dy = label_offset(word, marked)
        x, y = label[0] + dx, label[1] + dy
        eligible = set()
        for i, (axis, cut, d) in enumerate(word):
            if (x if axis == "V" else y) >= cut:
                eligible.add(i)
            if i in marked:
                if axis == "V":
                    y += d
                else:
                    x += d
        assert marked <= eligible
        new = eligible - marked
        if not new:
            return marked
        marked.add(max(new) if reverse else min(new))


def has_witness(near_v, near_h):
    # The radii are doubled. Test V_active(a) >= b/4 and H_active(b) >= a/4.
    # Shrink a to its last included vertical edge, then take b as large as allowed.
    vertical_weight = 0
    for a2, weight in sorted(near_v):
        vertical_weight += weight
        b2 = 8 * vertical_weight
        if 8 * sum(w for dist, w in near_h if dist <= b2) >= a2:
            return True
    return False


def check(word):
    # At the last cut, the two extremes on its column are obtained by
    # activating none or all of the preceding perpendicular cuts.
    expected_area = sum(6 * abs(d) * (6 * abs(earlier_d) + earlier_d)
                        for i, (axis, _, d) in enumerate(word)
                        for earlier_axis, _, earlier_d in word[:i]
                        if earlier_axis != axis)
    cost = max(sum(abs(d) for direction, _, d in word if direction == axis)
               for axis in "HV")
    cuts = [cut for _, cut, _ in word]
    margin = 8 * cost + 2
    cells = range(min(cuts) - margin, max(cuts) + margin + 1)
    lost = witnesses = 0
    for point in product(cells, repeat=2):
        actual, near_v, near_h = move(word, point)
        dx, dy = label_offset(word, actual)
        label = (point[0] - dx, point[1] - dy)
        first = replay(word, label, reverse=False)
        last = replay(word, label, reverse=True)
        assert first == last
        assert first <= actual
        missed = first != actual
        if has_witness(near_v, near_h):
            assert missed
            witnesses += 1
        lost += missed
    assert lost == expected_area
    return len(cells)**2, lost, witnesses


if __name__ == "__main__":
    words = [
        [("H", 0, 1), ("V", 0, 1)],
        [("H", 0, -1), ("V", 0, 1)],
        [("V", -2, 2), ("V", 3, -1)],
        [("H", -2, 2), ("V", 1, -1), ("V", 1, 1), ("H", -2, -2)],
    ]
    rng = Random(20261130)
    for _ in range(8):
        directions = list("HHHVVV")
        rng.shuffle(directions)
        words.append([(direction, rng.randrange(-8, 9), rng.choice((-2, -1, 1, 2)))
                      for direction in directions])
    totals = [sum(values) for values in zip(*(check(word) for word in words))]
    print(len(words), "words,", totals[0], "starting cells,", totals[1],
          "missed cells,", totals[2], "cells with one-sided jump witnesses")
