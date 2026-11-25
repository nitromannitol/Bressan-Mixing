"""Compare both exact inverse endpoint permutations on every unit pixel.

Run with Python and NumPy. Each unit pixel carries its far-side integer ID.
All square operations are rigid on individual pixels, so IDs give a direct
test of the combinatorial motion and of the prescribed half-band coloring.
"""
from collections import defaultdict

import numpy as np


class PixelTorus:
    def __init__(self, period):
        self.period = period
        self.index = np.arange(period)
        self.data = np.arange(period**2, dtype=np.int32).reshape(period, period)
        self.columns = self.index.copy()
        self.offsets = np.zeros(period, dtype=np.int64)

    def translate(self, start, end, amount):
        self.offsets[start:end] = (self.offsets[start:end] + amount) % self.period

    def transpose(self, source, target, width):
        left = slice(source, source + width)
        right = slice(target, target + width)
        for values in (self.columns, self.offsets):
            saved = values[left].copy()
            values[left] = values[right]
            values[right] = saved

    def materialize(self, start, end):
        columns = self.columns[start:end, None]
        rows = (self.index - self.offsets[start:end, None]) % self.period
        return self.data[columns, rows]

    def rotate_clockwise(self, start, width):
        # Inverse of (x,y) -> (width-1-y,x) within each square.
        cells = self.materialize(start, start + width)
        squares = cells.reshape(width, -1, width).transpose(1, 0, 2)
        image = squares.transpose(0, 2, 1)[:, :, ::-1]
        self.data[self.columns[start:start + width], :] = image.transpose(
            1, 0, 2).reshape(width, self.period)
        self.offsets[start:start + width] = 0


def endpoints(ratio, levels):
    top = ratio**levels
    period = 4 * ratio * top
    active = period - 16 * top
    stop = period - 4 * top
    lag = 0
    events = defaultdict(list)
    for level in range(1, levels + 1):
        radius = ratio**level
        for end in range(4 * radius, active + 1, 4 * radius):
            opening = end + lag
            closing = opening + 2 * radius
            target = closing + 8 * (radius // ratio)
            assert target + 2 * radius < stop
            events[opening].append((1, radius, end, target))
            events[closing].append((0, radius, end, target))
        lag += 2 * radius
    physical = PixelTorus(period)
    logical = PixelTorus(period)
    for cursor in range(active + lag, 0, -1):
        if cursor % 2:
            for torus in (physical, logical):
                torus.translate(cursor, stop, -2 * ratio)
        for opening, radius, end, target in sorted(events[cursor], reverse=True):
            source = end - 2 * radius
            physical.transpose(source, target, 2 * radius)
            if opening:
                logical.translate(source, end, -2 * ratio * radius)
                logical.translate(target, target + 2 * radius, 2 * ratio * radius)
                for torus in (physical, logical):
                    torus.rotate_clockwise(end - 4 * radius, 4 * radius)
    matched = 0
    for start in range(0, period, 32):
        stop_x = min(start + 32, period)
        actual = physical.materialize(start, stop_x)
        expected = logical.materialize(start, stop_x)
        np.testing.assert_array_equal(actual, expected)
        if start < active:
            colors = actual[:active - start] % period < period // 2
            matched += int(np.count_nonzero(colors[::2] != colors[1::2]))
    fraction = matched / (active * period // 2)
    print(f"B={ratio}, J={levels}: identical on {period**2:,} pixels; "
          f"{fraction:.6%} opposite-color active leaf pairs")


def check_admissible_parameters(guard=8):
    """Follow leaf labels over the whole active strip at B=64 and J=2."""
    ratio = 64
    radii = (ratio, ratio**2)
    top = radii[-1]
    period = 4 * ratio * top
    active = period - 16 * top
    return_line = period - 4 * top
    rng = np.random.default_rng(113)
    left = 2 * rng.integers(active // 2, size=2048)
    initial_x = np.stack((left, left + 1))
    initial_y = np.tile(rng.integers(period, size=left.size), (2, 1))
    physical = (initial_x.copy(), initial_y.copy())
    logical = (initial_x.copy(), initial_y.copy())
    events = defaultdict(list)
    lag = 0
    for radius in radii:
        for end in range(4 * radius, active + 1, 4 * radius):
            opening = end + lag
            closing = opening + 2 * radius
            target = closing + guard * (radius // ratio)
            events[opening].append((1, radius, end, target))
            events[closing].append((0, radius, end, target))
        lag += 2 * radius
    previous = 0
    for cursor in sorted(events):
        # x is constant between even events. A pixel with index x is just
        # to the right of each odd seam t <= x and left of any later seam.
        for x, y in (physical, logical):
            last = np.minimum(cursor - 1, x)
            ticks = np.maximum(0, (last + 1) // 2 - previous // 2)
            y[:] = (y + 2 * ratio * ticks * (x < return_line)) % period
        for opening, radius, end, target in sorted(events[cursor]):
            width = 4 * radius
            source = end - 2 * radius
            if opening:
                for x, y in (physical, logical):
                    inside = (x >= end - width) & (x < end)
                    row = (y[inside] // width) * width
                    old_x = x[inside].copy()
                    x[inside] = end - 1 - (y[inside] - row)
                    y[inside] = row + old_x - (end - width)
                x, y = logical
                y[(x >= source) & (x < end)] += 2 * ratio * radius
                y[(x >= target) & (x < target + 2 * radius)] -= 2 * ratio * radius
                y[:] %= period
            x = physical[0]
            in_source = (x >= source) & (x < end)
            in_target = (x >= target) & (x < target + 2 * radius)
            x[in_source] += target - source
            x[in_target] -= target - source
        previous = cursor
    disagreements = np.any(np.stack(physical) != np.stack(logical), axis=0)
    opposite = (physical[1][0] < period // 2) != (physical[1][1] < period // 2)
    return np.count_nonzero(disagreements), np.mean(opposite)


if __name__ == "__main__":
    endpoints(8, 2)
    endpoints(16, 1)
    endpoints(32, 1)
    for guard in (8, 0):
        disagreements, opposite = check_admissible_parameters(guard)
        print(f"B=64, J=2, guard={guard}: {disagreements} endpoint disagreements "
              f"among 4096 labels; {opposite:.6%} opposite-color pairs")
        if guard == 8:
            assert disagreements == 0
        else:
            assert disagreements > 0
