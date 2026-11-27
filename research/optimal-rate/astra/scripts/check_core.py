"""Exact checks for mixed row/column boundary data on the integer lattice."""

from itertools import product
from random import Random


def endpoint(word, x, y):
    for axis, cut, sign in word:
        if axis == "V":
            y += sign * (x >= cut)
        else:
            x += sign * (y >= cut)
    return x, y


def mixed_box(word):
    vertical = [cut for axis, cut, sign in word if axis == "V"]
    horizontal = [cut for axis, cut, sign in word if axis == "H"]
    if not vertical or not horizontal:
        return range(0), range(0)
    return (range(min(vertical) - len(horizontal), max(vertical) + len(horizontal) + 1),
            range(min(horizontal) - len(vertical), max(horizontal) + len(vertical) + 1))


def counts(word):
    columns, rows = mixed_box(word)
    if not columns:
        return 0, 0
    h = sum(axis == "H" for axis, cut, sign in word)
    empty = excess = 0
    for y in rows:
        mult = [0] * len(columns)
        for x in range(columns.start - h, columns.stop + h):
            q, _ = endpoint(word, x, y)
            if q in columns:
                mult[q - columns.start] += 1
        empty += mult.count(0)
        excess += sum(max(0, n - 1) for n in mult)
    return empty, excess


def swap(word):
    return [("H" if axis == "V" else "V", cut, sign) for axis, cut, sign in word]


def witnesses():
    p2 = [("V", 0, -1)] + [("H", 0, -1)] * 2 + [("V", -1, 1)] * 2 + [("H", 1, 1)]
    assert counts(p2) == (5, 2) and counts(swap(p2)) == (0, 4)
    for r in range(2, 8):
        word = [("V", 0, -1)]
        word += [("H", 2*s, -1) for s in range(1, r) for _ in range(2)]
        word += [("V", 1-2*s, 1) for s in range(1, r) for _ in range(2)]
        word += [("H", 2*r-1, 1)]
        assert counts(word) == (5*(r-1), r)
    for w, r in product(range(2, 5), repeat=2):
        word = [("V", 2*j+3, -1) for j in range(w)]
        word += [("V", 2*j+2, 1) for j in range(w)]
        word += [("H", 2*s+4, -1) for s in range(1, r) for _ in range(2*w)]
        word += [("V", 2-(s-1)*2*w, 1) for s in range(1, r) for _ in range(2)]
        assert counts(word)[0] == w*(r-1)
        word += [("H", 2*r+3, 1)]
        assert counts(word)[0] == (2*w+2)*(r-1)+w
    print("Integer lattice witness families passed.")




def eliminate(word, orientation, lo, hi):
    """Restrict q (for V) or the initial row (for H) to integers [lo,hi)."""
    known = {}
    opposite_count = sum(axis != orientation for axis, _, _ in word)
    for i, (axis, cut, _) in enumerate(word):
        if axis == orientation:
            if cut <= lo - opposite_count:
                known[i] = 1
            elif cut >= hi + opposite_count:
                known[i] = 0
    new = []
    for i, (axis, cut, sign) in enumerate(word):
        if i in known:
            continue
        if axis == "V" and orientation == "H":
            cut += sum(word[j][2] * bit for j, bit in known.items() if j > i)
        if axis == "H" and orientation == "V":
            cut -= sum(word[j][2] * bit for j, bit in known.items() if j < i)
        new.append((axis, cut, sign))
    return new


def multiplicity(word, q, r):
    h = sum(axis == "H" for axis, cut, sign in word)
    return sum(endpoint(word, p, r)[0] == q for p in range(q-h, q+h+1))


def check_restriction():
    rng = Random(28473)
    for _ in range(1000):
        word = [(rng.choice("HV"), rng.randint(-9, 9), rng.choice([-1, 1]))
                for i in range(rng.randrange(15))]
        for direction in "VH":
            lo = rng.randint(-12, 12)
            hi = lo + rng.randint(1, 7)
            reduced = eliminate(word, direction, lo, hi)
            for k in range(lo, hi):
                for other in (-9, 0, 9, rng.randint(-13, 13)):
                    q, r = (k, other) if direction == "V" else (other, k)
                    assert multiplicity(reduced, q, r) == multiplicity(word, q, r)
    print("Local word restriction passed for both mixed coordinates.")




def split_intervals(domain, width, offset):
    start = domain.start - (domain.start - offset) % width
    return [range(max(domain.start, x), min(domain.stop, x + width))
            for x in range(start, domain.stop, width)]


def restricting_tree(word, cols, rows, k, rng, depth=0):
    v = sum(axis == "V" for axis, cut, sign in word)
    h = len(word) - v
    if not v or not h:
        return 0, depth
    if len(cols) > 2*k*h:
        cut_axis, domain, block_width = "V", cols, k*h
    elif len(rows) > 2*k*v:
        cut_axis, domain, block_width = "H", rows, k*v
    else:
        empty = sum(multiplicity(word, q, r) == 0 for q in cols for r in rows)
        assert empty <= len(cols)*len(rows) <= 4*k*k*v*h
        return empty, depth

    charges = 0
    for offset in range(block_width):
        children = split_intervals(domain, block_width, offset)
        assert sum(map(len, children)) == len(domain)
        for child in children:
            reduced = eliminate(word, cut_axis, child.start, child.stop)
            n_v = sum(axis == "V" for axis, cut, sign in reduced)
            charges += n_v*(len(reduced)-n_v)
    assert charges*k <= block_width*(k+2)*v*h

    total, max_depth = 0, depth
    for child in split_intervals(domain, block_width, rng.randrange(block_width)):
        reduced = eliminate(word, cut_axis, child.start, child.stop)
        child_cols, child_rows = (child, rows) if cut_axis == "V" else (cols, child)
        empty, height = restricting_tree(reduced, child_cols, child_rows, k, rng, depth+1)
        total += empty
        max_depth = max(max_depth, height)
    return total, max_depth


def check_tree():
    rng = Random(50223)
    maximum = 0
    for _ in range(180):
        word = [(rng.choice("HV"), rng.randint(-27, 27), rng.choice([-1, 1]))
                for i in range(rng.randrange(3, 12))]
        v = sum(axis == "V" for axis, cut, sign in word)
        h = len(word) - v
        if not v or not h:
            continue
        q, r = mixed_box(word)
        d = v.bit_length() + h.bit_length()
        for k in (1, 2, 2*d):
            empty, depth = restricting_tree(word, q, r, k, rng)
            assert (empty, depth <= d) == (counts(word)[0], True)
            maximum = max(maximum, depth)
    print("Restriction-tree counts, expected charges and depths passed. Maximum depth", maximum)


def check_torus():
    for d in range(1, 6):
        w = 10*d + 16
        n = 2*w
        row = set()
        col = set()
        for x0, y0 in product(range(n), repeat=2):
            y = (y0 - (2*d <= x0 < w+1-2*d)) % n
            x = (x0 - 2*d*(2 <= y < w-1)) % n
            y = (y + 2*(d <= x < w+1-d)) % n
            x = (x + d*(3 <= y < w-2)) % n
            row.add((x, y0))
            col.add((x0, y))
        assert (n*n-len(row), n*n-len(col)) == (11*d, 8*d)
    print("Five periodic witness sizes passed.")


if __name__ == "__main__":
    witnesses()
    check_restriction()
    check_tree()
    check_torus()
